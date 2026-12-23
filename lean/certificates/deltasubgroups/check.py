"""Independent enumeration of signed subgroups for Section 7, with their indices.

Run from lean using python3 -B certificates/deltasubgroups/check.py.
This reports the number of cases covered by the universal Lean theorems.
Use --lean DIR to generate certificates for all counts, or replay.sh for the full check.
No part of the proof relies on trusting this calculation.
"""
from argparse import ArgumentParser
from collections import Counter
from math import gcd
from pathlib import Path
import re

LEVELS = [
    207, 213, 216, 225, 240, 252, 279, 285, 300, 320, 324, 336, 351, 360, 375,
    384, 392, 400, 429, 480, 504, 600, 640, 648, 675, 720, 756, 784, 800, 1080, 1440,
]


def signed_subgroups(n):
    units = [a for a in range(1, n) if gcd(n, a) == 1]
    subgroups = [frozenset([1, n-1])]
    known = set(subgroups)
    for h in subgroups:
        # Representatives of the cosets modulo h suffice for this join.
        seen = set(h)
        for a in units:
            if a in seen:
                continue
            seen.update(a*b % n for b in h)
            k = set(h)
            x = a
            while x not in h:
                k.update(x*b % n for b in h)
                x = x*a % n
            new = frozenset(k)
            if new not in known:
                known.add(new)
                subgroups.append(new)
    # Test the least possible order first in joinOK.
    return sorted(subgroups, key=len)


def lean_module(n, groups):
    """Emit kernel-checkable batches to bound the maximum memory used by reduction."""
    entries = [f"(0x{sum(1 << x for x in h):x}, {len(h)})" for h in groups]
    lines = ["import Count", "open Paper60.IndependentWork.GenusEnumeration", "", f"namespace Paper60.LargeSubgroups.Level{n}",
             "set_option maxHeartbeats 15000000", "set_option maxRecDepth 20000", ""]
    names = []
    for i in range(0, len(entries), 8):
        name = f"g{i}"
        names.append(name)
        lines.append(f"private def {name} : List (ℕ × ℕ) := [")
        lines.append(",\n".join(entries[i:i+8]) + "]")
    lines += ["private def masks := " + " ++ ".join(names),
              f"private theorem h : header {n} masks = true := by decide +kernel"]
    for name in names:
        lines.append(f"private theorem h{name} : rows {n} masks {name} = true := by decide +kernel")
    proof = "h" + names[-1]
    right = names[-1]
    # Keep both row lists explicit, so elaboration never reduces the entire join table.
    for name in reversed(names[:-1]):
        proof = f"(@Paper60.LargeSubgroups.append {n} masks {name} {right} h{name} {proof})"
        right = f"({name} ++ {right})"
    lines += [f"private theorem cert : checkB {n} masks = true := @check {n} masks h {proof}",
              f"theorem result : properCount {n} = {len(groups)-1} := by",
              "  rw [proper_eq cert (by decide)]", "  rfl", "#print axioms result",
              f"end Paper60.LargeSubgroups.Level{n}", ""]
    return "\n".join(lines)


def lean_total(total):
    lines = [f"import Level{n}" for n in LEVELS]
    lines += ["", "namespace Paper60.LargeSubgroups", "set_option maxHeartbeats 2400000",
              "noncomputable def countAt (n : ℕ) := if h : n = 0 then 0 else @properCount n ⟨h⟩",
              f"def levels : List ℕ := {LEVELS}",
              "theorem levels_checked : levels.Nodup ∧ levels.length = 31 := by decide +kernel",
              f"theorem total : (levels.map countAt).sum = {total} := by",
              "  simp only [levels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]",
              "  simp only [countAt, Nat.succ_ne_zero, dite_false,"]
    lines.append("    " + ",\n    ".join(f"Level{n}.result" for n in LEVELS) + "]")
    lines += ["  rfl", "#print axioms total", "end Paper60.LargeSubgroups", ""]
    return "\n".join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="directory for the optional Lean certificates")
    args = parser.parse_args()
    if args.lean:
        args.lean.mkdir(exist_ok=True, parents=True)
    directory = Path(__file__).resolve().parents[3] / 'logs' / 'perdelta'
    total = 0
    compared = 0
    for n in LEVELS:
        groups = signed_subgroups(n)
        order = max(map(len, groups))
        counts = Counter(order // len(h) for h in groups)
        assert counts[1] == 1
        proper = len(groups) - 1
        total += proper
        if args.lean:
            (args.lean / f"Level{n}.lean").write_text(lean_module(n, groups))
        log = directory / f'N{n}.log'
        if log.exists():
            match = re.search(rf'PERDELTA N={n} subgroups=(\d+) fail=(\d+)', log.read_text())
            assert match and int(match.group(1)) == proper, n
            compared += 1
        print(n, proper, " ".join(f"{i}:{c}" for i, c in sorted(counts.items()) if i > 1))
    if args.lean:
        (args.lean / 'Total.lean').write_text(lean_total(total))
    print("Proper signed subgroups", total, "levels", len(LEVELS), "matched logs", compared)


if __name__ == '__main__':
    main()
