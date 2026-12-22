#!/usr/bin/env bash
# Negative control suite for C_13b > 1671/2000 (Lean v4.36.0):
# For each control:
#   - Verifies that the unmodified baseline succeeds (exit 0) first.
#   - Applies the targeted mathematical/structural mutation.
#   - Verifies both nonzero exit AND exact expected kernel/gate diagnostics.
#   - Exercises the production scripts/check_axioms.py gate across positive,
#     forbidden-axiom, duplicate-target, and malformed-input edge cases.
set -euo pipefail

REPO_DIR="${1:?usage: $0 BUILT_LEAN_REPO_DIR}"
REPO_DIR=$(cd "$REPO_DIR" && pwd -P)
CHECK_AXIOMS="$REPO_DIR/scripts/check_axioms.py"
if [ ! -f "$CHECK_AXIOMS" ]; then
  echo "FAIL: missing production axiom gate at $CHECK_AXIOMS" >&2
  exit 1
fi

TMP_DIR=$(mktemp -d /tmp/c13b_neg_ctrl.XXXXXX)
trap 'rm -rf "$TMP_DIR"' EXIT

strip_module() {
  python3 - "$1" "$2" <<'PY'
import pathlib, sys
s = pathlib.Path(sys.argv[1]).read_text()
s = s.replace("module\n", "", 1).replace("@[expose] public section\n", "", 1).replace("public import ", "import ")
pathlib.Path(sys.argv[2]).write_text(s)
PY
}

echo "=== Negative Control 1: Mutate a single Taylor leaf witness in Chunk00.lean ==="
strip_module "$REPO_DIR/C13b/Cert/Chunk00.lean" "$TMP_DIR/Chunk00_base.lean"
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/Chunk00_base.lean" > "$TMP_DIR/neg1_base.log" 2>&1)
echo "  Baseline Chunk00_base.lean compiled cleanly (exit=0)"

python3 - "$TMP_DIR/Chunk00_base.lean" "$TMP_DIR/Chunk00_mut.lean" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
m = re.search(r"\.leaf \.(l0|l1|l2)", s)
if not m:
    sys.exit("Could not find Taylor leaf to mutate")
s2 = s[:m.start()] + ".leaf .wedge" + s[m.end():]
assert s2 != s
pathlib.Path(sys.argv[2]).write_text(s2)
PY

set +e
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/Chunk00_mut.lean" > "$TMP_DIR/neg1_mut.log" 2>&1)
rc1=$?
set -e
if [ "$rc1" -eq 0 ]; then
  echo "FAIL: Mutated Chunk00 unexpectedly compiled!" >&2
  exit 1
fi
if ! grep -Fq "Not a definitional equality:" "$TMP_DIR/neg1_mut.log" || \
   ! grep -Fq "is not definitionally equal to the right-hand side" "$TMP_DIR/neg1_mut.log"; then
  echo "FAIL: Mutated Chunk00 failed without the exact expected definitional-equality diagnostic:" >&2
  cat "$TMP_DIR/neg1_mut.log" >&2
  exit 1
fi
echo "PASS (Negative Control 1): Baseline passed; mutated leaf rejected by Lean kernel (exit=$rc1)"
grep -Em 2 "Not a definitional equality:|is not definitionally equal to the right-hand side" "$TMP_DIR/neg1_mut.log" || true

echo "=== Negative Control 2: Tighten TARGET_2A_W2 from 0.835505 to 0.900000 in CertChecker ==="
python3 - "$REPO_DIR/C13b/CertChecker.lean" "$REPO_DIR/C13b/Cert/Chunk00.lean" "$TMP_DIR/Neg2_base.lean" "$TMP_DIR/Neg2_mut.lean" <<'PY'
import pathlib, re, sys
chk = pathlib.Path(sys.argv[1]).read_text()
old = "Nat.mul 167101 W2_INT"
new = "Nat.mul 180000 W2_INT"
assert old in chk, "TARGET_2A_W2 formula not found"
chk = chk.replace("module\n", "", 1).replace("@[expose] public section\n", "", 1).replace("public import ", "import ")
c0 = pathlib.Path(sys.argv[2]).read_text()
blocks = re.findall(r"(private def tree_\d+ : CertTree :=.*?private theorem tree_\d+_ok :.*?rfl)", c0, re.S)
chosen = next((b for b in blocks if ".l0" in b or ".l1" in b or ".l2" in b), None)
assert chosen, "Could not find Taylor subtree in Chunk00.lean"
body = chosen.replace("private ", "")
base_src = chk.replace("end C13b", "\n" + body + "\n\nend C13b")
mut_src = base_src.replace(old, new, 1)
assert mut_src != base_src
pathlib.Path(sys.argv[3]).write_text(base_src)
pathlib.Path(sys.argv[4]).write_text(mut_src)
PY

(cd "$REPO_DIR" && lake env lean "$TMP_DIR/Neg2_base.lean" > "$TMP_DIR/neg2_base.log" 2>&1)
echo "  Baseline Neg2_base.lean (167101/200000) compiled cleanly (exit=0)"

set +e
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/Neg2_mut.lean" > "$TMP_DIR/neg2_mut.log" 2>&1)
rc2=$?
set -e
if [ "$rc2" -eq 0 ]; then
  echo "FAIL: Tightened TARGET_2A_W2=0.90 unexpectedly compiled!" >&2
  exit 1
fi
if ! grep -Fq "Not a definitional equality:" "$TMP_DIR/neg2_mut.log" || \
   ! grep -Fq "is not definitionally equal to the right-hand side" "$TMP_DIR/neg2_mut.log"; then
  echo "FAIL: Tightened TARGET_2A_W2 failed without the exact expected definitional-equality diagnostic:" >&2
  cat "$TMP_DIR/neg2_mut.log" >&2
  exit 1
fi
echo "PASS (Negative Control 2): Baseline passed; tightened bound rejected by Lean kernel (exit=$rc2)"
grep -Em 2 "Not a definitional equality:|is not definitionally equal to the right-hand side" "$TMP_DIR/neg2_mut.log" || true

echo "=== Negative Control 3: Drop a subtree split in Master.lean ==="
strip_module "$REPO_DIR/C13b/Cert/Master.lean" "$TMP_DIR/Master_base.lean"
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/Master_base.lean" > "$TMP_DIR/neg3_base.log" 2>&1)
echo "  Baseline Master_base.lean compiled cleanly (exit=0)"

python3 - "$TMP_DIR/Master_base.lean" "$TMP_DIR/Master_drop.lean" <<'PY'
import pathlib, sys
s = pathlib.Path(sys.argv[1]).read_text()
assert "sub_0_bound" in s and "sub_1_bound" in s
s2 = s.replace("sub_1_bound", "sub_0_bound", 1)
assert s2 != s
pathlib.Path(sys.argv[2]).write_text(s2)
PY

set +e
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/Master_drop.lean" > "$TMP_DIR/neg3_mut.log" 2>&1)
rc3=$?
set -e
if [ "$rc3" -eq 0 ]; then
  echo "FAIL: Dropped subtree in Master.lean unexpectedly compiled!" >&2
  exit 1
fi
if ! grep -Fq "Application type mismatch:" "$TMP_DIR/neg3_mut.log" || \
   ! grep -Fq "sub_0_bound" "$TMP_DIR/neg3_mut.log"; then
  echo "FAIL: Dropped subtree failed without the exact expected Application type mismatch on sub_0_bound:" >&2
  cat "$TMP_DIR/neg3_mut.log" >&2
  exit 1
fi
echo "PASS (Negative Control 3): Baseline passed; dropped subtree rejected by Lean kernel (exit=$rc3)"
grep -Em 2 "Application type mismatch:|sub_0_bound" "$TMP_DIR/neg3_mut.log" || true

echo "=== Negative Control 4: Production axiom gate (check_axioms.py) ==="
THM1="C13b.c13b_weak_universal_cover_lb"
THM2="C13b.c13b_lebesgue_universal_cover_lb"

# 4a. Baseline genuine Solution axioms MUST pass production gate
cat > "$TMP_DIR/PosAxioms.lean" <<EOF
import Solution
#print axioms $THM1
#print axioms $THM2
EOF
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/PosAxioms.lean" > "$TMP_DIR/neg4_base.log" 2>&1)
python3 "$CHECK_AXIOMS" "$TMP_DIR/neg4_base.log" "$THM1" "$THM2"
echo "  Control 4a (baseline genuine Solution axioms) passed production gate (exit=0)"

# 4b. Extra custom axiom MUST be rejected by production gate
cat > "$TMP_DIR/NegAxiom.lean" <<'EOF'
import Solution
axiom bogus_extra_axiom : True
theorem bogus_thm : True := bogus_extra_axiom
#print axioms bogus_thm
EOF
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/NegAxiom.lean" > "$TMP_DIR/neg4_custom.log" 2>&1)
set +e
python3 "$CHECK_AXIOMS" "$TMP_DIR/neg4_custom.log" "bogus_thm" > "$TMP_DIR/neg4_custom_gate.log" 2>&1
rc4b=$?
set -e
if [ "$rc4b" -eq 0 ] || ! grep -Fq "FORBIDDEN AXIOMS DETECTED" "$TMP_DIR/neg4_custom_gate.log"; then
  echo "FAIL (4b): Production axiom gate did not reject extra custom axiom!" >&2
  cat "$TMP_DIR/neg4_custom_gate.log" >&2
  exit 1
fi
echo "  Control 4b rejected extra custom axiom: $(cat "$TMP_DIR/neg4_custom_gate.log")"

# 4c. Duplicated first target + missing second target MUST be rejected
cat > "$TMP_DIR/neg4_dup.log" <<EOF
'$THM1' depends on axioms: [propext, Classical.choice, Quot.sound]
'$THM1' depends on axioms: [propext, Classical.choice, Quot.sound]
EOF
set +e
python3 "$CHECK_AXIOMS" "$TMP_DIR/neg4_dup.log" "$THM1" "$THM2" > "$TMP_DIR/neg4_dup_gate.log" 2>&1
rc4c=$?
set -e
if [ "$rc4c" -eq 0 ] || ! grep -Fq "DUPLICATE AXIOM ENTRY" "$TMP_DIR/neg4_dup_gate.log"; then
  echo "FAIL (4c): Production axiom gate accepted duplicated target!" >&2
  cat "$TMP_DIR/neg4_dup_gate.log" >&2
  exit 1
fi
echo "  Control 4c rejected duplicated target: $(cat "$TMP_DIR/neg4_dup_gate.log")"

# 4d. Malformed double-comma list MUST be rejected
cat > "$TMP_DIR/neg4_comma.log" <<EOF
'$THM1' depends on axioms: [propext,, Classical.choice, Quot.sound]
'$THM2' depends on axioms: [propext, Classical.choice, Quot.sound]
EOF
set +e
python3 "$CHECK_AXIOMS" "$TMP_DIR/neg4_comma.log" "$THM1" "$THM2" > "$TMP_DIR/neg4_comma_gate.log" 2>&1
rc4d=$?
set -e
if [ "$rc4d" -eq 0 ] || ! grep -Fq "MALFORMED AXIOM IDENTIFIER LIST" "$TMP_DIR/neg4_comma_gate.log"; then
  echo "FAIL (4d): Production axiom gate accepted malformed double-comma axiom list!" >&2
  cat "$TMP_DIR/neg4_comma_gate.log" >&2
  exit 1
fi
echo "  Control 4d rejected double-comma list: $(cat "$TMP_DIR/neg4_comma_gate.log")"

# 4e. Malformed empty bracket list [] MUST be rejected
cat > "$TMP_DIR/neg4_empty.log" <<EOF
'$THM1' depends on axioms: []
'$THM2' depends on axioms: [propext, Classical.choice, Quot.sound]
EOF
set +e
python3 "$CHECK_AXIOMS" "$TMP_DIR/neg4_empty.log" "$THM1" "$THM2" > "$TMP_DIR/neg4_empty_gate.log" 2>&1
rc4e=$?
set -e
if [ "$rc4e" -eq 0 ] || ! grep -Fq "MALFORMED EMPTY AXIOM BRACKETS" "$TMP_DIR/neg4_empty_gate.log"; then
  echo "FAIL (4e): Production axiom gate accepted malformed empty [] brackets!" >&2
  cat "$TMP_DIR/neg4_empty_gate.log" >&2
  exit 1
fi
echo "  Control 4e rejected empty brackets: $(cat "$TMP_DIR/neg4_empty_gate.log")"

# 4f. Unexpected extra axiom-free theorem report (generated by Lean) MUST be rejected
cat > "$TMP_DIR/NegExtraFree.lean" <<EOF
import Solution
theorem extra_free_thm : True := True.intro
#print axioms $THM1
#print axioms $THM2
#print axioms extra_free_thm
EOF
(cd "$REPO_DIR" && lake env lean "$TMP_DIR/NegExtraFree.lean" > "$TMP_DIR/neg4_free.log" 2>&1)
set +e
python3 "$CHECK_AXIOMS" "$TMP_DIR/neg4_free.log" "$THM1" "$THM2" > "$TMP_DIR/neg4_free_gate.log" 2>&1
rc4f=$?
set -e
if [ "$rc4f" -eq 0 ] || ! grep -Fq "THEOREM SET MISMATCH" "$TMP_DIR/neg4_free_gate.log"; then
  echo "FAIL (4f): Production axiom gate accepted unexpected extra axiom-free theorem!" >&2
  cat "$TMP_DIR/neg4_free_gate.log" >&2
  exit 1
fi
echo "  Control 4f rejected unexpected extra axiom-free theorem: $(cat "$TMP_DIR/neg4_free_gate.log")"

echo "PASS (Negative Control 4): Production axiom gate validated across all 6 sub-cases (4a-4f)"
echo "=== ALL 4 NEGATIVE CONTROLS PASSED ==="
