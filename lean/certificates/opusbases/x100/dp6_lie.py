"""Lie algebra certificate for the toric sextic del Pezzo surface (level-independent).

Run from lean/ with `python3 -I -B certificates/opusbases/x100/dp6_lie.py`. Writes
Paper60/OpusBases/DP6/LieData.lean.

For a 7 × 7 matrix X the quadric Xᵀ B_l + B_l X (B_l twice the symmetric matrix of the l-th
binomial) lies in the span of the binomials only if its torus restriction vanishes:
Φ_k(Xᵀ B_l + B_l X) = Σ_{a,b} K[l][k][a][b] X[a][b] = 0 for the 19 lattice points k of twice the
hexagon, where K[l][k][a][b] = 2 Σ_j [wt b + wt j = U19 k] B_l[a][j] (`DP6.KZ`). The rows (l, k)
have rank 46 and their common kernel is spanned by the identity and the two diagonal weight
matrices. This script finds, by propagation, sparse integral combinations of rows giving
  d · X[a][b]                                   for every a ≠ b, and
  d · (X[i][i] − X[0][0] − w1(i)(X[1][1] − X[0][0]) − w2(i)(X[3][3] − X[0][0]))   for every i.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path

root = Path.cwd()
W1 = [0, 1, 1, 0, -1, -1, 0]
W2 = [0, 0, 1, 1, 0, -1, -1]
BINOM = [((1, 4), (0, 0)), ((2, 5), (0, 0)), ((3, 6), (0, 0)), ((1, 3), (0, 2)), ((2, 4), (0, 3)),
         ((3, 5), (0, 4)), ((4, 6), (0, 5)), ((1, 5), (0, 6)), ((2, 6), (0, 1))]
U19 = [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1),
       (2, 1), (1, 2), (-1, 1), (-2, -1), (-1, -2), (1, -1),
       (2, 0), (2, 2), (0, 2), (-2, 0), (-2, -2), (0, -2)]


def mon(a, b):
    return [[int(i == a and j == b) + int(i == b and j == a) for j in range(7)] for i in range(7)]


BZ = []
for (a, b), (c, d) in BINOM:
    m1, m2 = mon(a, b), mon(c, d)
    BZ.append([[m1[i][j] - m2[i][j] for j in range(7)] for i in range(7)])


def wsum(i, j):
    return (W1[i] + W1[j], W2[i] + W2[j])


def K(l, k, a, b):
    return 2 * sum(BZ[l][a][j] for j in range(7) if wsum(b, j) == U19[k])


ROWS = [(l, k) for l in range(9) for k in range(19)]
KM = {(l, k): {(a, b): K(l, k, a, b) for a in range(7) for b in range(7) if K(l, k, a, b)}
      for (l, k) in ROWS}


def combine(lam):
    v = {}
    for r, c in lam.items():
        for e, x in KM[r].items():
            v[e] = v.get(e, 0) + c * x
    return {e: x for e, x in v.items() if x != 0}


known = {}
changed = True
while changed:
    changed = False
    for r in ROWS:
        nz = list(KM[r])
        unk = [e for e in nz if e not in known]
        if len(unk) == 1 and unk[0][0] != unk[0][1]:
            u = unk[0]
            lam = {r: Fraction(1, KM[r][u])}
            for e in nz:
                if e != u:
                    for rr, c in known[e].items():
                        lam[rr] = lam.get(rr, 0) - c * Fraction(KM[r][e], KM[r][u])
            lam = {x: c for x, c in lam.items() if c != 0}
            assert combine(lam) == {u: 1}
            known[u] = lam
            changed = True
assert len(known) == 42


def diag_target(i):
    t = {}

    def add(e, c):
        t[e] = t.get(e, 0) + c
    add((i, i), 1)
    add((0, 0), -1)
    add((1, 1), -W1[i])
    add((0, 0), W1[i])
    add((3, 3), -W2[i])
    add((0, 0), W2[i])
    return {e: c for e, c in t.items() if c != 0}


diag = {}
for i in range(7):
    T = diag_target(i)
    if not T:
        diag[i] = {}
        continue
    # a single row whose support is diagonal and proportional to T, or a pair of such rows
    found = None
    drows = [r for r in ROWS if KM[r] and all(a == b for a, b in KM[r])]
    for r in drows:
        v = KM[r]
        if set(v) == set(T):
            ratio = Fraction(v[next(iter(T))], T[next(iter(T))])
            if all(Fraction(v[e]) == ratio * T[e] for e in T):
                found = {r: 1 / ratio}
                break
    if found is None:
        for r1 in drows:
            for r2 in drows:
                if r1 >= r2:
                    continue
                for c2 in [Fraction(p, q) for p in range(-4, 5) for q in (1, 2) if p]:
                    lam = {r1: Fraction(1), r2: c2}
                    v = combine(lam)
                    if v and set(v) == set(T):
                        ratio = Fraction(v[next(iter(T))], T[next(iter(T))])
                        if all(v[e] == ratio * T[e] for e in T):
                            found = {r: c / ratio for r, c in lam.items()}
                            break
                if found:
                    break
            if found:
                break
    assert found is not None, i
    assert combine(found) == T
    diag[i] = found


def integral(lam):
    d = lcm(*[c.denominator for c in lam.values()]) if lam else 1
    return [((l, k), int(c * d)) for (l, k), c in sorted(lam.items())], d


def lst(items):
    return "[" + ", ".join(f"(({l}, {k}), {c})" for (l, k), c in items) + "]"


off_rows = []
for a in range(7):
    row = []
    for b in range(7):
        if a == b:
            row.append(([], 1))
        else:
            row.append(integral(known[(a, b)]))
    off_rows.append(row)
diag_rows = [integral(diag[i]) for i in range(7)]

out = """import Paper60.OpusBases.DP6.LieDefs

/-! Generated by certificates/opusbases/x100/dp6_lie.py. Sparse integral certificates for the Lie
algebra of the toric sextic del Pezzo surface: `lamOff a b` combines the equations
`Φ_k(Xᵀ B_l + B_l X) = 0` into `dOff a b · X a b` (`a ≠ b`), and `lamDiag i` into
`dDiag i · (X i i − X 0 0 − w1 i (X 1 1 − X 0 0) − w2 i (X 3 3 − X 0 0))`. -/

namespace Paper60.OpusBases.DP6

set_option maxRecDepth 100000

/-- Certificates for the off-diagonal entries. -/
def lamOff : Fin 7 → Fin 7 → List ((Fin 9 × Fin 19) × ℤ) :=
  ![""" + ",\n    ".join("![" + ", ".join(lst(x[0]) for x in row) + "]" for row in off_rows) + """]

def dOff : Fin 7 → Fin 7 → ℤ :=
  ![""" + ", ".join("![" + ", ".join(str(x[1]) for x in row) + "]" for row in off_rows) + """]

/-- Certificates for the diagonal entries. -/
def lamDiag : Fin 7 → List ((Fin 9 × Fin 19) × ℤ) :=
  ![""" + ", ".join(lst(x[0]) for x in diag_rows) + """]

def dDiag : Fin 7 → ℤ := ![""" + ", ".join(str(x[1]) for x in diag_rows) + """]

theorem off_check : ((List.finRange 7).all fun a => (List.finRange 7).all fun b =>
    a == b || certOK (lamOff a b) (dOff a b) (offT a b)) = true := by
  decide +kernel

theorem diag_check : ((List.finRange 7).all fun i =>
    certOK (lamDiag i) (dDiag i) (diagT i)) = true := by
  decide +kernel

end Paper60.OpusBases.DP6
"""
(root / "Paper60/OpusBases/DP6/LieData.lean").write_text(out)
print("ok", max(len(v) for v in known.values()), [len(diag[i]) for i in range(7)])
