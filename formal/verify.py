#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Erdos686.carry_transfer
Erdos686.choose_dvd
Erdos686.construction
Erdos686.block_eq
Erdos686.lcm_construction
Erdos686.lcm_witness
Erdos686.denominator_factorization
Erdos686.prime_dvd_denominator
Erdos686.carry_dvd_denominator
Erdos686.two_choices
Erdos686.two_choices_with_carry'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("carry_transfer", ": r ≤ k % r + (k + 2*n)", ": r < k % r + (k + 2*n)"),
    ("choose_dvd", "(k + 2*n + k).choose k :=", "(k + n + 2*k).choose k :="),
    ("construction", "(2*k + 2*n).factorial /", "(2*k + n).factorial /"),
    ("block_eq", "= (n + k).factorial /", "= (n + k + 1).factorial /"),
    ("lcm_construction", "2 ≤ k ∧ n + k ≤ m ∧ (∏", "2 < k ∧ n + k ≤ m ∧ (∏"),
    ("lcm_witness", "∃ N : ℕ, 2 ≤ N ∧", "∃ N : ℕ, 3 ≤ N ∧"),
    ("denominator_factorization", "b.factorization p - a.factorization p", "a.factorization p - b.factorization p"),
    ("prime_dvd_denominator", "p ∣ ((a : ℚ) / b).den", "p^2 ∣ ((a : ℚ) / b).den"),
    ("carry_dvd_denominator", "p ∣ ((∏", "p^2 ∣ ((∏"),
    ("two_choices", "1 / (8 * b) ≤ x ∧", "1 / (4 * b) ≤ x ∧"),
    ("two_choices_with_carry", "1 < x + Int.fract t ∧", "2 < x + Int.fract t ∧"),
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
