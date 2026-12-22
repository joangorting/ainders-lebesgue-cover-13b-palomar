#!/usr/bin/env bash
# Complete local Palomar-stack verification script for C_13b > 1671/2000 (Lean v4.36.0).
# Runs inside the already-built Lean repo root with Lean v4.36.0 toolchain on PATH.
# Cross-platform timing (macOS /usr/bin/time -l, Linux /usr/bin/time -v, or plain fallback).
# Explicitly records EXIT_CODE for every gate.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1

if [ "$#" -ne 1 ]; then
  echo "usage: $0 OUTSIDE_OUTPUT_DIR" >&2
  exit 64
fi
mkdir -p "$1"
out=$(cd "$1" && pwd -P)
root=$(pwd -P)
prefix=$(lean --print-prefix)

TIME_CMD=()
if [ "$(uname -s)" = "Darwin" ] && [ -x /usr/bin/time ]; then
  TIME_CMD=(/usr/bin/time -l)
elif [ -x /usr/bin/time ] && /usr/bin/time -v true >/dev/null 2>&1; then
  TIME_CMD=(/usr/bin/time -v)
fi

run_logged() {
  local logfile="$1"
  shift
  set +e
  if [ "${#TIME_CMD[@]}" -gt 0 ]; then
    "${TIME_CMD[@]}" "$@" > "$logfile" 2>&1
  else
    "$@" > "$logfile" 2>&1
  fi
  local rc=$?
  set -e
  echo "EXIT_CODE=$rc" >> "$logfile"
  return "$rc"
}

echo "=== Lean version ==="
lean --version
test "$(lean --short-version)" = '4.36.0'

echo "=== [1/7] Strict Production Axiom Gate ==="
cat > "$out/CheckAxioms.lean" <<'EOF'
import Solution
#print axioms C13b.c13b_weak_universal_cover_lb
#print axioms C13b.c13b_lebesgue_universal_cover_lb
EOF
lake env lean "$out/CheckAxioms.lean" > "$out/axioms.log" 2>&1
cat "$out/axioms.log"
python3 "$root/scripts/check_axioms.py" "$out/axioms.log" \
  C13b.c13b_weak_universal_cover_lb \
  C13b.c13b_lebesgue_universal_cover_lb | tee "$out/axioms_gate.log"
echo "EXIT_CODE=0" >> "$out/axioms_gate.log"

echo "=== [2/7] Definitional & Semantic Fidelity Check (scripts/Fidelity.lean) ==="
set +e
if [ "${#TIME_CMD[@]}" -gt 0 ]; then
  "${TIME_CMD[@]}" lake env lean "$root/scripts/Fidelity.lean" > "$out/fidelity.log" 2> "$out/fidelity.time"
else
  lake env lean "$root/scripts/Fidelity.lean" > "$out/fidelity.log" 2> "$out/fidelity.time"
fi
rc_fid=$?
set -e
echo "EXIT_CODE=$rc_fid" >> "$out/fidelity.time"
cat "$out/fidelity.log"
test "$rc_fid" -eq 0
python3 "$root/scripts/check_axioms.py" "$out/fidelity.log" \
  C13bFidelity.isWeakConvexUniversalCover_iff_isConvexUniversalCover \
  C13bFidelity.catalogCoverAreas_eq_coverAreas \
  C13bFidelity.catalog_lebesgue_universal_cover_lb \
  C13bFidelity.exists_finite_area_convexUniversalCover | tee "$out/fidelity_axioms_gate.log"
echo "EXIT_CODE=0" >> "$out/fidelity_axioms_gate.log"

echo "=== [3/7] Negative Controls (scripts/negative_controls.sh) ==="
run_logged "$out/negative_controls.log" bash "$root/scripts/negative_controls.sh" "$root"
cat "$out/negative_controls.log"

echo "=== [4/7] Isolated Challenge compile + leanexport (Challenge & Solution) ==="
lake env python3 -I -S -B - "$out" "$prefix" <<'PY'
import os, pathlib, sys, re, secrets, json
out, prefix = map(pathlib.Path, sys.argv[1:])
cfg = json.loads(pathlib.Path('comparator.json').read_text())
names = ['C13b.c13b_weak_universal_cover_lb', 'C13b.c13b_lebesgue_universal_cover_lb']
axs = ['propext', 'Quot.sound', 'Classical.choice']
if (cfg['challenge_module'] != 'Challenge' or cfg['solution_module'] != 'Solution' or
    cfg['theorem_names'] != names or cfg['permitted_axioms'] != axs or
    cfg.get('definition_names') or
    set(cfg) - {'challenge_module','solution_module','theorem_names','definition_names','permitted_axioms','enable_nanoda'}):
    sys.exit('unexpected comparator.json contract')
t = (prefix/'src/lean/lake/Lake/CLI/Check.lean').read_text()
s = t.split('def primitiveTargets', 1)[1].split('def builtinTargets', 1)[0]
prims = re.findall(r"^\s*\x60\x60([A-Za-z0-9._]+),?\s*$", s, re.M)
if len(prims) != 26 or prims[0] != 'Nat.add' or prims[-1] != 'outParam':
    sys.exit('unrecognized Lean primitive targets')
allnames = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', *names, *axs, *prims]
(out/'targets.txt').write_text('\n'.join(allnames) + '\n')
alias = 'PalomarCanonical' + secrets.token_hex(12)
(out/'alias.txt').write_text(alias + '\n')
cfg['challenge_module'] = alias + '.Challenge'
cfg.pop('enable_nanoda', None)
cfg['external_kernels'] = {}
(out/'local.json').write_text(json.dumps(cfg, indent=2) + '\n')
paths = [pathlib.Path(p).resolve() for p in os.environ['LEAN_PATH'].split(':') if p]
deps = [prefix/'lib/lean', *[p for p in paths if '/.lake/packages/' in str(p)]]
if not any('mathlib' in str(p) for p in deps):
    sys.exit('missing local Mathlib')
(out/'deps.path').write_text(':'.join(map(str, deps)) + '\n')
print(f'Prepared export targets: {len(allnames)} total ({len(names)} theorems + {len(prims)} primitives)')
PY

alias=$(cat "$out/alias.txt")
targets=()
while IFS= read -r line; do targets+=("$line"); done < "$out/targets.txt"
mkdir -p "$out/$alias"

echo "--- Isolated Challenge compile (Mathlib-only LEAN_PATH) ---"
(
  export LEAN_PATH="$(cat "$out/deps.path")"
  run_logged "$out/challenge_compile.log" lean -o "$out/$alias/Challenge.olean" "$root/Challenge.lean"
  export LEAN_PATH="$out:$LEAN_PATH"
  if [ "${#TIME_CMD[@]}" -gt 0 ]; then
    "${TIME_CMD[@]}" leanexport "$alias.Challenge" -- "${targets[@]}" > "$out/challenge.ndjson" 2> "$out/challenge_export.time"
  else
    leanexport "$alias.Challenge" -- "${targets[@]}" > "$out/challenge.ndjson" 2> "$out/challenge_export.time"
  fi
)
echo "--- Solution leanexport (35 targets, comparator + con-ron) ---"
if [ "${#TIME_CMD[@]}" -gt 0 ]; then
  "${TIME_CMD[@]}" lake env leanexport Solution -- "${targets[@]}" > "$out/solution.ndjson" 2> "$out/solution_export.time"
else
  lake env leanexport Solution -- "${targets[@]}" > "$out/solution.ndjson" 2> "$out/solution_export.time"
fi
echo "--- Solution leanexport (2 theorem targets, nanoda_bin) ---"
if [ "${#TIME_CMD[@]}" -gt 0 ]; then
  "${TIME_CMD[@]}" lake env leanexport Solution -- C13b.c13b_weak_universal_cover_lb C13b.c13b_lebesgue_universal_cover_lb > "$out/solution_nanoda.ndjson" 2> "$out/solution_nanoda_export.time"
else
  lake env leanexport Solution -- C13b.c13b_weak_universal_cover_lb C13b.c13b_lebesgue_universal_cover_lb > "$out/solution_nanoda.ndjson" 2> "$out/solution_nanoda_export.time"
fi

ls -lh "$out/challenge.ndjson" "$out/solution.ndjson" "$out/solution_nanoda.ndjson"
shasum -a 256 "$root/Challenge.lean" "$out/challenge.ndjson" "$out/solution.ndjson" "$out/solution_nanoda.ndjson" | tee "$out/export_sha256.txt"

cat > "$out/nanoda.json" <<EOF
{
  "export_file_path": "$out/solution_nanoda.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF

echo "=== [5-7/7] Running leanchecker --fresh, nanoda_bin, con-ron --verified, and local comparator in parallel ==="
run_logged "$out/leanchecker_fresh.log" lake env leanchecker --fresh -v Solution &
pid_lc=$!

run_logged "$out/nanoda.log" nanoda_bin "$out/nanoda.json" &
pid_nanoda=$!

run_logged "$out/con_ron.log" con-ron --verified --jobs=2 "$out/solution.ndjson" &
pid_conron=$!

(
  cd "$out"
  unset LEAN_PATH
  run_logged "$out/comparator.log" lake comparator --inadvisably-no-sandbox \
    --config "$out/local.json" \
    --challenge-from-export "$out/challenge.ndjson" \
    --solution-from-export "$out/solution.ndjson"
) &
pid_comp=$!

set +e
wait "$pid_lc"; rc_lc=$?
wait "$pid_nanoda"; rc_nanoda=$?
wait "$pid_conron"; rc_conron=$?
wait "$pid_comp"; rc_comp=$?
set -e

cat > "$out/gate_summary.txt" <<EOF
axioms_gate=0
fidelity=0
negative_controls=0
leanchecker_fresh=$rc_lc
nanoda_bin=$rc_nanoda
con_ron_verified=$rc_conron
comparator_local_unsandboxed=$rc_comp
EOF
cat "$out/gate_summary.txt"

echo "--- leanchecker_fresh.log (tail) ---"
tail -n 20 "$out/leanchecker_fresh.log"
echo "--- nanoda.log ---"
cat "$out/nanoda.log"
echo "--- con_ron.log ---"
cat "$out/con_ron.log"
echo "--- comparator.log ---"
cat "$out/comparator.log"

if [ "$rc_lc" -ne 0 ] || [ "$rc_nanoda" -ne 0 ] || [ "$rc_conron" -ne 0 ] || [ "$rc_comp" -ne 0 ]; then
  echo "FAIL: One or more heavy verification gates failed!" >&2
  exit 1
fi

echo "=== ALL 7 PALOMAR-STACK CHECKS PASSED ==="
