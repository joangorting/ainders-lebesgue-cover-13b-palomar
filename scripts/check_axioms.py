#!/usr/bin/env python3
"""Strict production axiom gate for C13b Lean 4.36.0 verification.

Validates Lean `#print axioms` output (including multi-line wrapped axiom lists
and axiom-free `'thm' does not depend on any axioms` reports) against an exact
expected list of theorem names and the permitted standard axiom set
{propext, Classical.choice, Quot.sound}.

Strict validation rules:
  - Every non-empty line in the log must belong to a valid `#print axioms` report
    (stray lines, warnings, or unrecognized output are rejected).
  - Axiom lists must be non-empty comma-separated valid Lean identifiers with no
    empty entries (e.g. `[]` and `[propext,, Quot.sound]` are rejected) and no
    duplicate axioms within a single report.
  - Axiom-free reports (`'thm' does not depend on any axioms`) are parsed and
    counted toward the observed theorem set so unexpected axiom-free theorems
    cannot slip past undetected.
  - Missing targets, unexpected targets, duplicate targets, and any non-standard
    axiom are all rejected.
"""
import pathlib
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEPS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.S)
NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*(\.[A-Za-z_][A-Za-z0-9_.']*)*$")


def check_axioms_text(txt: str, expected_theorems: list[str]) -> tuple[bool, str]:
    expected_set = set(expected_theorems)
    if len(expected_set) != len(expected_theorems) or not expected_theorems:
        return False, f"INVALID EXPECTED THEOREM LIST: {expected_theorems}"

    lines = txt.splitlines()
    entries: list[str] = []
    i = 0
    while i < len(lines):
        raw = lines[i].strip()
        if not raw:
            i += 1
            continue
        if "depends on axioms:" in raw:
            buf = raw
            while "[" in buf and "]" not in buf and i + 1 < len(lines):
                i += 1
                nxt = lines[i].strip()
                if not nxt:
                    return False, f"UNEXPECTED BLANK LINE INSIDE AXIOM LIST: {buf}"
                buf = buf + " " + nxt
            entries.append(buf)
            i += 1
        elif "does not depend on any axioms" in raw:
            entries.append(raw)
            i += 1
        else:
            return False, f"UNEXPECTED NON-AXIOM LINE: {raw}"

    seen: list[str] = []
    for entry in entries:
        m_none = NONE_RE.match(entry)
        if m_none:
            thm = m_none.group(1)
            if thm in seen:
                return False, f"DUPLICATE AXIOM ENTRY FOR THEOREM: {thm}"
            seen.append(thm)
            continue

        m = DEPS_RE.match(entry)
        if not m:
            return False, f"MALFORMED AXIOM LINE: {entry}"
        thm = m.group(1)
        body = m.group(2).strip()
        if not body:
            return False, f"MALFORMED EMPTY AXIOM BRACKETS: {entry}"
        parts = [p.strip() for p in body.split(",")]
        if any(not p or not IDENT_RE.match(p) for p in parts):
            return False, f"MALFORMED AXIOM IDENTIFIER LIST: {entry}"
        if len(set(parts)) != len(parts):
            return False, f"DUPLICATE AXIOM IN SINGLE REPORT: {entry}"
        if thm in seen:
            return False, f"DUPLICATE AXIOM ENTRY FOR THEOREM: {thm}"
        seen.append(thm)
        bad = set(parts) - ALLOWED_AXIOMS
        if bad:
            return False, f"FORBIDDEN AXIOMS DETECTED: {sorted(bad)} in {entry}"

    seen_set = set(seen)
    missing = sorted(expected_set - seen_set)
    extra = sorted(seen_set - expected_set)
    if missing or extra:
        return (
            False,
            f"THEOREM SET MISMATCH: missing={missing}, unexpected={extra}, seen={seen}",
        )
    return (
        True,
        f"AXIOM GATE PASS: exact {len(seen)} target(s) {sorted(seen)} depend only on {sorted(ALLOWED_AXIOMS)}",
    )


def main(argv: list[str]) -> int:
    if len(argv) < 3:
        print(
            "usage: check_axioms.py AXIOMS_LOG EXPECTED_THM_1 [EXPECTED_THM_2 ...]",
            file=sys.stderr,
        )
        return 64
    log_path = pathlib.Path(argv[1])
    expected = argv[2:]
    txt = log_path.read_text(encoding="utf-8")
    ok, msg = check_axioms_text(txt, expected)
    print(msg, file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
