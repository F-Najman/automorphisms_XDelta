"""Table 1, row 5 (X_Δ(26), Δ = {1, 5, 21, 25}): forms, model, rank data, reductions.

Run from lean/ with `python3 -I -B certificates/opusbases/t1r5/forms.py` (Sage's Python). Writes
Paper60/OpusBases/T1R5/Data.lean, RankData.lean and TensorData.lean. Sage is used only to find the
data; every coefficient is checked in Lean.

S₂(Γ_Δ(26)) = S₂(Γ₀(26)) ⊕ S₂(26, χ) ⊕ S₂(26, χ̄), χ the cubic characters mod 13 (dimensions
2, 1, 1). With ψ the character mod 13 of order 12, ψ(2) = ζ = e^{2πi/12} = −ωi (`T1R5.Char`),
E_{a,t} = 26·E₁^{1,ψᵃ}(tτ) (a ∈ {1, 3, 7, 9, 11}, t ∈ {1, 2}) has coefficients in ℤ[ζ] = ℤ[ω][i],
recorded as pairs of pairs `((a, b), (c, d)) ↦ a + bω + (c + dω)i`. Twenty products are used:
E_{3,t}E_{9,u} (character ψ¹² = 1), E_{1,t}E_{7,u}, E_{9,t}E_{11,u} (character ψ⁸) and
E_{1,t}E_{3,u}, E_{7,t}E_{9,u} (character ψ⁴). The coordinates are
x₀, x₁ = the echelon basis of S₂(Γ₀(26)) (as in row 4, with E₂(τ) − 2E₂(2τ)), and the rational
x₂ = y + ȳ, x₃ = (y − ȳ)/√−3 for y ∈ S₂(26, ψ⁸), ȳ ∈ S₂(26, ψ⁴) the normalized newforms
(Sage's `CuspForms(chi, 2)` for the cubic characters mod 26 with χ(7) = ω, ω²).

The canonical model is rational in these coordinates (final45.sage gives it in y, ȳ):
Q = x₂² + 3x₃² − 4(x₀² − x₀x₁ + x₁²),
C = 40x₀³ + 48x₀²x₁ + 48x₀x₁² + 40x₁³ − 5x₂³ − 27x₂²x₃ + 45x₂x₃² + 27x₃³,
checked below the Sturm lengths 43 (weight four) and 64 (weight six) on Γ_Δ(26) (index 126).
x₀, x₁ are cusp forms because their squares are integral combinations of five weight-four cusp
eta quotients; x₂, x₃ because of the relations (T1R6-style argument in `T1R5.Forms`).
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm, gcd as mgcd
from pathlib import Path
import sys

from sage.all import (QQ, ZZ, CyclotomicField, CuspForms, Gamma0, DirichletGroup, PowerSeriesRing,
                      PolynomialRing, matrix, vector, divisors, sigma, prod)

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step  # noqa: E402

NS = "Paper60.OpusBases.T1R5"
INDEX = 126
S = 6 * INDEX // 12 + 1          # Sturm length in weight 6 (64)
S4 = 4 * INDEX // 12 + 1         # Sturm length in weight 4 (43)
assert (S, S4) == (64, 43)
PREC = 160

# ---------------------------------------------------------------- ℤ[ζ] = ℤ[ω][i]
K = CyclotomicField(12, 'z')
zg = K.gen()
Wg = zg**4          # ω
Ig = zg**3          # i
assert zg == -Wg * Ig
BAS = [K(1), Wg, Ig, Wg * Ig]
BM = matrix(QQ, [b.list() for b in BAS])


def toZ(c):
    """c ∈ ℤ[ζ] as ((a, b), (c, d)) with c = a + bω + (c + dω)i."""
    v = BM.solve_left(vector(QQ, K(c).list()))
    assert all(x in ZZ for x in v)
    v = [int(x) for x in v]
    return ((v[0], v[1]), (v[2], v[3]))


def fromZ(p):
    return p[0][0] + p[0][1] * Wg + (p[1][0] + p[1][1] * Wg) * Ig


R = PowerSeriesRing(K, 'q', default_prec=PREC)
DL = [0, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6]
for r in range(1, 13):
    assert pow(2, DL[r], 13) == r


def psi(a, d):
    d %= 13
    return K(0) if d == 0 else zg ** ((a * DL[d]) % 12)


def tabE(a, t, n):
    if n == 0:
        return -sum(k * psi(a, k) for k in range(13))
    if n % t:
        return K(0)
    return 26 * sum(psi(a, d) for d in divisors(n // t))


ESER = [(a, t) for a in [1, 3, 7, 9, 11] for t in [1, 2]]
NSER = len(ESER)
Ek = {k: [K(tabE(a, t, n)) for n in range(PREC)] for k, (a, t) in enumerate(ESER)}
Es = {k: R(Ek[k], PREC) for k in Ek}
D13 = DirichletGroup(13, K)
ps = [c for c in D13 if c(2) == zg][0]
for k, (a, t) in enumerate(ESER):
    B1 = sum(j * (ps ** a)(j) for j in range(13)) / 13
    assert Es[k][0] == -13 * B1


def idx(a, t):
    return ESER.index((a, t))


PRODS = ([(idx(3, t), idx(9, u)) for t in [1, 2] for u in [1, 2]]
         + [(idx(1, t), idx(7, u)) for t in [1, 2] for u in [1, 2]]
         + [(idx(9, t), idx(11, u)) for t in [1, 2] for u in [1, 2]]
         + [(idx(1, t), idx(3, u)) for t in [1, 2] for u in [1, 2]]
         + [(idx(7, t), idx(9, u)) for t in [1, 2] for u in [1, 2]])
NP = len(PRODS)
CHARS = [12] * 4 + [8] * 8 + [4] * 8          # a + b mod 12 class of each product
for (i, j), c in zip(PRODS, CHARS):
    assert (ESER[i][0] + ESER[j][0]) % 12 == c % 12
Pser = [Es[a] * Es[b] for a, b in PRODS]
lp = [[toZ(c) for c in P.padded_list(S)] for P in Pser]
cE = [1 - 2] + [-24 * (sigma(n, 1) - (2 * sigma(n // 2, 1) if n % 2 == 0 else 0))
                for n in range(1, PREC)]
cEser = R([K(c) for c in cE], PREC)

# ---------------------------------------------------------------- the coordinates
S0 = [R([K(c) for c in f.padded_list(PREC)], PREC)
      for f in CuspForms(Gamma0(26), 2).q_expansion_basis(PREC)]
D26 = DirichletGroup(26, K)
cub = [c for c in D26 if c.order() == 3]
chiA = [c for c in cub if c(7) == Wg][0]
chiB = [c for c in cub if c(7) == Wg**2][0]
assert all(chiA(d) == psi(8, d) for d in range(26) if mgcd(d, 26) == 1)
assert all(chiB(d) == psi(4, d) for d in range(26) if mgcd(d, 26) == 1)
y2 = R([K(c) for c in CuspForms(chiA, 2).q_expansion_basis(PREC)[0].padded_list(PREC)], PREC)
y3 = R([K(c) for c in CuspForms(chiB, 2).q_expansion_basis(PREC)[0].padded_list(PREC)], PREC)
s3 = 2 * Wg + 1
X = [S0[0], S0[1], y2 + y3, (y2 - y3) / s3]
assert all(c in ZZ for f in X for c in f.padded_list(PREC))
xs = [[int(c) for c in f.padded_list(S)] for f in X]


def vecK(f):
    return vector(K, f.padded_list(PREC))


def solve_subset(rows_idx, extra, target):
    """Express target in the span of the products rows_idx (and extra series), greedy basis."""
    sers = [Pser[k] for k in rows_idx] + extra
    basis, rows = [], []
    for k, f in enumerate(sers):
        v = vecK(f)
        if matrix(K, rows + [v]).rank() > len(rows):
            rows.append(v)
            basis.append(k)
    sol = matrix(K, rows).solve_left(vecK(target))
    full = [K(0)] * len(sers)
    for k, c in zip(basis, sol):
        full[k] = c
    return full


coef = []
triv = list(range(4))
for i in range(2):
    full = solve_subset(triv, [cEser], X[i])
    cs = full[:4] + [K(0)] * (NP - 4)
    coef.append((cs, full[4]))
c8 = solve_subset(list(range(4, 12)), [], y2)
c4 = solve_subset(list(range(12, 20)), [], y3)
cy2 = [K(0)] * 4 + c8 + [K(0)] * 8
cy3 = [K(0)] * 12 + c4
coef.append(([a + b for a, b in zip(cy2, cy3)], K(0)))
coef.append(([(a - b) / s3 for a, b in zip(cy2, cy3)], K(0)))
cnum, enum, cden = [], [], []
for i, (cs, e) in enumerate(coef):
    den = lcm(*[int(QQ(c).denominator()) for z_ in cs + [e] for c in K(z_).list()])
    cden.append(den)
    cnum.append([toZ(den * z_) for z_ in cs])
    assert QQ(den * e) in ZZ
    enum.append(int(den * e))
    lhs = sum(fromZ(cnum[i][k]) * Pser[k] for k in range(NP)) + K(enum[i]) * cEser
    assert (lhs - den * X[i]).add_bigoh(PREC - 2) == 0

# ---------------------------------------------------------------- the canonical model
Rx = PolynomialRing(QQ, "x0,x1,x2,x3")
Xg = Rx.gens()
Qp = Xg[2]**2 + 3*Xg[3]**2 - 4*(Xg[0]**2 - Xg[0]*Xg[1] + Xg[1]**2)
C8 = (40*Xg[0]**3 + 48*Xg[0]**2*Xg[1] + 48*Xg[0]*Xg[1]**2 + 40*Xg[1]**3 - 5*Xg[2]**3
      - 27*Xg[2]**2*Xg[3] + 45*Xg[2]*Xg[3]**2 + 27*Xg[3]**3)
assert (Qp(*X)).add_bigoh(PREC - 5) == 0 and (C8(*X)).add_bigoh(PREC - 5) == 0
# the relations X_a·Q, C8 span a lattice of index 4 in its saturation; the cubic used is the
# primitive Cp = (C8 + ℓ·Q)/4 with ℓ linear, the smallest such (coefficients, then length)
bestC = None
for ls in product(range(-3, 4), repeat=4):
    Cn = C8 + sum(l * Xg[a] * Qp for a, l in enumerate(ls))
    if all(QQ(c) % 4 == 0 for c in Cn.coefficients()):
        Cn = Cn / 4
        key = (max(abs(c) for c in Cn.coefficients()), len(Cn.coefficients()), ls)
        if bestC is None or key < bestC[0]:
            bestC = (key, Cn)
Cp = bestC[1]
assert (Cp(*X)).add_bigoh(PREC - 5) == 0
# the relations in y, ȳ used for cuspidality: y ȳ = x₀² − x₀x₁ + x₁², A y³ + B ȳ³ = (x₀+x₁)(5x₀²+x₀x₁+5x₁²)
Acoef, Bcoef = 1 - 3 * Wg, 4 + 3 * Wg
assert (y2 * y3 - (X[0]**2 - X[0]*X[1] + X[1]**2)).add_bigoh(PREC - 5) == 0
assert (Acoef * y2**3 + Bcoef * y3**3
        - (X[0] + X[1]) * (5*X[0]**2 + X[0]*X[1] + 5*X[1]**2)).add_bigoh(PREC - 5) == 0
mons2 = [(a, b) for a in range(4) for b in range(a, 4)]
mons3 = [(a, b, c) for a in range(4) for b in range(a, 4) for c in range(b, 4)]


def mon(t):
    m = Rx(1)
    for i in t:
        m *= Xg[i]
    return m


def coeff(f, t):
    return f.monomial_coefficient(mon(t))


QUAD = [(int(coeff(Qp, t)), t) for t in mons2 if coeff(Qp, t) != 0]
CUB = [(int(coeff(Cp, t)), t) for t in mons3 if coeff(Cp, t) != 0]


def conv(a, b):
    return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(S)]


jq = {(a, b): conv(xs[a], xs[b]) for a in range(4) for b in range(a, 4)}


def q2(a, b):
    return jq[(min(a, b), max(a, b))]


def cube(a, b, c):
    return conv(q2(a, b), xs[c])


for n in range(S):
    assert sum(c * q2(*t)[n] for c, t in QUAD) == 0
    assert sum(c * cube(*t)[n] for c, t in CUB) == 0

# ---------------------------------------------------------------- weight-four eta quotients
DIVS = [1, 2, 13, 26]
ETA = [[1, 1, 3, 3], [1, 3, 3, 1], [3, 1, 1, 3], [3, 3, 1, 1], [-1, 5, 5, -1]]
NE = len(ETA)
P = S4 - 1
orders = [sum(d * a for d, a in zip(DIVS, e)) // 24 for e in ETA]
jets = []
for e, o in zip(ETA, orders):
    row = [int(j == o) for j in range(PREC)]
    for d, a in zip(DIVS, e):
        for _ in range(abs(a)):
            row = euler_step(row, d, a > 0)
    jets.append(row)
etaser = [R([K(c) for c in row], PREC) for row in jets]
Meta = matrix(K, [vecK(f) for f in etaser])
SQ = []
for i in range(2):
    sol = Meta.solve_left(vecK(X[i] * X[i]))
    assert all(c in ZZ for c in sol)
    SQ.append([int(c) for c in sol])
    for n in range(S4):
        assert q2(i, i)[n] == sum(SQ[i][j] * jets[j][n] for j in range(NE))

# ---------------------------------------------------------------- pivots, pairs, triples
rels = [Xg[a] * Qp for a in range(4)] + [Cp]
QPIV = (2, 2)
assert coeff(Qp, QPIV) == 1
# no 5 × 5 minor of the relations is unimodular here: take one of smallest determinant DC,
# then the smallest scaled inverse
best = None
for Sx in combinations(range(20), 5):
    Mx = matrix(ZZ, [[coeff(f, mons3[i]) for f in rels] for i in Sx])
    d = abs(Mx.det())
    if d:
        key = (d, max(abs(c) for c in (d * Mx.inverse()).list()))
        if best is None or key < best[0]:
            best = (key, Sx)
DC = int(best[0][0])
PIV3 = [mons3[i] for i in best[1]]
PAIRS = [t for t in mons2 if t != QPIV]
TRIPLES = [t for t in mons3 if t not in PIV3]
assert len(PAIRS) == 9 and len(TRIPLES) == 15

# ---------------------------------------------------------------- Lean helpers
SUB = "₀₁₂₃"
SUP = {2: "²", 3: "³"}


def monstr(t):
    out = ""
    for i in sorted(set(t)):
        out += "x" + SUB[i] + SUP.get(t.count(i), "")
    return out


def mat(Mx):
    return "![" + ", ".join("![" + ", ".join(str(v) for v in row) + "]" for row in Mx) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def pz(p):
    return "((%d, %d), (%d, %d))" % (p[0][0], p[0][1], p[1][0], p[1][1])


def zlist(name, xs_):
    return f"def {name} : List Z12 :=\n  [{', '.join(pz(p) for p in xs_)}]\n"


def arr(name, v):
    return (f"def {name}Data : Array ℤ := #[{', '.join(map(str, v))}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n")


def lin_int(terms):
    out = ""
    for c, s in terms:
        if c == 0:
            continue
        a = abs(c)
        t = s if a == 1 else "%d * %s" % (a, s)
        if not out:
            out = t if c > 0 else "-" + t
        else:
            out += (" + " if c > 0 else " - ") + t
    return out


# ---------------------------------------------------------------- Data.lean
L = []
A = L.append
A(f"import {NS}.Char")
A("import Paper60.SectionSeven.ResidualPackedEta\n")
A("/-! Generated by certificates/opusbases/t1r5/forms.py. Coefficient tables below the weight-six")
A(f"Sturm length {S} on `Γ_Δ(26)` (index {INDEX}): the weight-one series `E'_k = E a t` (`T1R5.Char`,")
A("coefficients in `ℤ[ζ] = ℤ[ω][i]`), the twenty products `P_k = E'_{pa k} E'_{pb k}`, the corrected")
A("series `E₂(τ) − 2E₂(2τ)` (`lcE`), the coordinates `x_i` with")
A("`cden_i x_i = Σₖ cnum_ik P_k + enum_i (E₂ − 2E₂(2τ))`, the products `x_a x_b`, `x_a x_b x_c`;")
A(f"five weight-four cusp eta quotients on `Γ₀(26)` through `q^{P}` (Euler certificates) with")
A(f"`x_i² = Σⱼ sqc_ij ηⱼ` (`i = 0, 1`) below the weight-four Sturm length {S4}; kernel checks of every")
A("table and of the quadric and the cubic. -/\n")
A(f"namespace {NS}")
A("open Paper60.SectionSeven.Residual")
A("open PowerSeries\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"def etaExponent (i : Fin {NE}) (d : ℕ) : ℤ :=")
A("  match d with")
for d, col in zip(DIVS, zip(*ETA)):
    A(f"  | {d} => {vec(col)} i")
A("  | _ => 0\n")
A(f"def etaOrder : Fin {NE} → ℕ := {vec(orders)}\n")
A("theorem eta_order_infinity :")
A(f"    ∀ i : Fin {NE}, ∑ d ∈ (26 : ℕ).divisors, (d : ℤ) * etaExponent i d = 24 * (etaOrder i : ℤ) := by")
A("  decide +kernel\n")
A(f"noncomputable def etaSeries (i : Fin {NE}) : PowerSeries ℤ :=")
A("  etaEulerSeries 26 (etaExponent i) (etaOrder i)\n")
A(f"private def ds : List ℕ := [{','.join(map(str, DIVS))}]")
final = []
for i, e in enumerate(ETA):
    row = [int(j == orders[i]) for j in range(P + 1)]
    names = [f"(jetMonomial (etaOrder {i}))"]
    chks = []
    for j, (d, pos) in enumerate([(d, a > 0) for d, a in zip(DIVS, e) for _ in range(abs(a))]):
        row = euler_step(row, d, pos)
        names.append(f"eta{i}_{j}")
        a_, b_ = names[-2:] if pos else names[-2:][::-1]
        A(f"private def {names[-1]} : PackedJet := {packed_jet(row)}")
        A(f"private theorem etaCheck{i}_{j} : ∀ n : Fin {P + 1}, sparseCoefficient {d} {a_} n = {b_} n := by")
        A("  decide +kernel")
        chks.extend(["by decide", f"etaCheck{i}_{j}"])
    assert row == jets[i][:P + 1]
    A(f"private theorem etaRow{i} (n : ℕ) (hn : n ≤ {P}) :")
    A(f"    coeff n (etaSeries {i}) = {names[-1]} n :=")
    A(f"  etaCoeff_of_stages (precision := {P}) (N := 26) (by decide)")
    A(f"    ds (etaExponent {i}) (etaOrder {i}) (by decide) (by decide)")
    A(f"    [{', '.join(names[1:-1])}] {names[-1]} ⟨{', '.join(chks)}, trivial⟩ n hn\n")
    final.append(names[-1])
A(f"def etaJet : Fin {NE} → ℕ → ℤ := {vec(final)}\n")
A(f"theorem etaJet_coeff (i : Fin {NE}) (n : ℕ) (hn : n ≤ {P}) : coeff n (etaSeries i) = etaJet i n := by")
A("  fin_cases i")
for i in range(NE):
    A(f"  · exact etaRow{i} _ hn")
A("")
A("/-- Table lookup in `ℤ[ζ]`. -/")
A("def gdz12 (l : List Z12) (n : ℕ) : Z12 := l.getD n 0\n")
A("/-- Table lookup in `ℤ`. -/")
A("def gdz (l : List ℤ) (n : ℕ) : ℤ := l.getD n 0\n")
A("/-- Cauchy product in `ℤ[ζ]`. -/")
A("def zconv (a b : ℕ → Z12) (n : ℕ) : Z12 :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, mul12 (a p.1) (b p.2)\n")
A("/-- Cauchy product in `ℤ`. -/")
A("def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2\n")
for k, (a, t) in enumerate(ESER):
    A(f"/-- `E {a} {t}`. -/")
    A(zlist(f"le{k}", [toZ(c) for c in Ek[k][:S]]))
A(f"def le : Fin {NSER} → List Z12 := ![" + ", ".join(f"le{k}" for k in range(NSER)) + "]\n")
A("/-- `E'_k = E (ea k) (et k)`. -/")
A(f"def ea : Fin {NSER} → ℕ := {vec([a for a, t in ESER])}")
A(f"def et : Fin {NSER} → ℕ := {vec([t for a, t in ESER])}\n")
A(f"theorem chk_e : ∀ (k : Fin {NSER}), ∀ n < {S}, tabE (ea k) (et k) n = gdz12 (le k) n := by")
A("  decide +kernel\n")
A("/-- The products `P_k = E'_{pa k} · E'_{pb k}`. -/")
A(f"def pa : Fin {NP} → Fin {NSER} := {vec([a for a, b in PRODS])}")
A(f"def pb : Fin {NP} → Fin {NSER} := {vec([b for a, b in PRODS])}\n")
for k in range(NP):
    A(zlist(f"lp{k}", lp[k]))
A(f"def lp : Fin {NP} → List Z12 := ![" + ", ".join(f"lp{k}" for k in range(NP)) + "]\n")
A(f"theorem chk_p : ∀ (k : Fin {NP}), ∀ n < {S}, zconv (gdz12 (le (pa k))) (gdz12 (le (pb k))) n =")
A("    gdz12 (lp k) n := by")
A("  decide +kernel\n")
A("/-- `E₂(τ) − 2E₂(2τ)`. -/")
A(f"def lcE : List ℤ := [{', '.join(map(str, cE[:S]))}]\n")
A(f"theorem chk_cE : ∀ n < {S}, (if n = 0 then (1 - 2 : ℤ) else")
A("    -24 * ((ArithmeticFunction.sigma 1 n : ℤ) -")
A("      if 2 ∣ n then 2 * (ArithmeticFunction.sigma 1 (n / 2) : ℤ) else 0)) = gdz lcE n := by")
A("  decide +kernel\n")
for i in range(4):
    A(arr(f"jx{i}", xs[i]))
A("def jx : Fin 4 → ℕ → ℤ := ![jx0, jx1, jx2, jx3]\n")
A("/-- `cden_i x_i = Σₖ cnum_ik P_k + enum_i (E₂ − 2E₂(2τ))`. -/")
A(f"def cnum : Fin 4 → Fin {NP} → Z12 :=")
A("  ![" + ",\n    ".join("![" + ", ".join(pz(p) for p in cnum[i]) + "]" for i in range(4)) + "]\n")
A(f"def enum : Fin 4 → ℤ := {vec(enum)}\n")
A(f"def cden : Fin 4 → ℤ := {vec(cden)}\n")
A(f"theorem chk_x : ∀ (i : Fin 4), ∀ n < {S},")
A("    (∑ k, mul12 (cnum i k) (gdz12 (lp k) n)) + ((enum i * gdz lcE n, 0), 0) =")
A("      ((cden i * jx i n, 0), 0) := by")
A("  decide +kernel\n")
A("/-- `x_i² = Σⱼ sqc_ij ηⱼ` for `i = 0, 1`. -/")
A(f"def sqc : Fin 2 → Fin {NE} → ℤ := {mat(SQ)}\n")
A("/-- The tables of `x₀`, `x₁`. -/")
A("def jxt : Fin 2 → ℕ → ℤ := ![jx0, jx1]\n")
A(f"theorem sq_check : ∀ (i : Fin 2) (n : Fin {S4}), conv (jxt i) (jxt i) n = ∑ j, sqc i j * etaJet j n := by")
A("  decide +kernel\n")
for (a, b) in jq:
    A(arr(f"jq{a}{b}", jq[(a, b)]))
A("/-- The products `x_a x_b`, as a symmetric matrix of tables. -/")
A("def jq : Fin 4 → Fin 4 → ℕ → ℤ :=")
A("  ![" + ", ".join("![" + ", ".join("jq%d%d" % (min(a, b), max(a, b)) for b in range(4)) + "]"
                     for a in range(4)) + "]\n")
A(f"theorem jq_check : ∀ (a b : Fin 4) (n : Fin {S}), conv (jx a) (jx b) n = jq a b n := by")
A("  decide +kernel\n")
A("/-- Coefficient `n` of `x_a x_b x_c`. -/")
A("def cubeJet (a b c : Fin 4) (n : ℕ) : ℤ := conv (jq a b) (jx c) n\n")
A(f"theorem quad_check : ∀ n : Fin {S}, "
  + lin_int([(c, "jq %d %d n" % t) for c, t in QUAD]) + " = 0 := by")
A("  decide +kernel\n")
A(f"theorem cubic_check : ∀ n : Fin {S},")
A("    " + lin_int([(c, "cubeJet %d %d %d n" % t) for c, t in CUB]) + " = 0 := by")
A("  decide +kernel\n")
A(f"end {NS}")
outdir = root / "Paper60/OpusBases/T1R5"
outdir.mkdir(parents=True, exist_ok=True)
(outdir / "Data.lean").write_text("\n".join(L) + "\n")


# ---------------------------------------------------------------- RankData.lean
def certificate(rows, start):
    k = len(rows)
    cols, basis = [], []
    for s in range(start, S):
        v = [Fraction(row[s]) for row in rows]
        for piv, w in basis:
            if v[piv] != 0:
                g = v[piv] / w[piv]
                v = [x - g * yy for x, yy in zip(v, w)]
        nz = next((i for i in range(k) if v[i] != 0), None)
        if nz is not None:
            basis.append((nz, v))
            cols.append(s)
        if len(cols) == k:
            break
    assert len(cols) == k, "no certificate"
    Pm = [[row[s] for s in cols] for row in rows]
    inv = matrix(QQ, Pm).inverse()
    d = lcm(*[int(QQ(x).denominator()) for x in inv.list()])
    Inv = [[int(x * d) for x in row] for row in inv.rows()]
    for i in range(k):
        for j in range(k):
            assert sum(Pm[i][t] * Inv[t][j] for t in range(k)) == (d if i == j else 0)
    return cols, Pm, Inv, d


secS, _, secInv, secD = certificate(xs, 1)
prodS, prodVal, prodInv, prodD = certificate([q2(a, b) for a, b in PAIRS], 2)
cubS, cubVal, cubInv, cubD = certificate([cube(*t) for t in TRIPLES], 3)

L = []
A = L.append
A(f"import {NS}.Data\n")
A("/-! Generated by certificates/opusbases/t1r5/forms.py. Sample coefficients and integral inverses")
A("for the four forms `x_j`, the nine products `x_a x_b` in `pairs` (all monomials but "
  + f"`{monstr(QPIV)}`) and")
A("the fifteen products `x_a x_b x_c` in `triples` (all cubic monomials but the five pivots")
A(", ".join("`%s`" % monstr(t) for t in PIV3) + f", which carry a minor of determinant `{DC}` of the")
A("relations `X_a·Q` and `C`). The kernel checks the sample values and the three inverses. -/")
A(f"namespace {NS}\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"/-- The nine quadratic monomials kept (all but `{monstr(QPIV)}`). -/")
A("def pairs : Fin 9 → Fin 4 × Fin 4 :=")
A("  ![" + ", ".join("(%d, %d)" % t for t in PAIRS) + "]\n")
A("/-- The fifteen cubic monomials kept. -/")
A("def triples : Fin 15 → Fin 4 × Fin 4 × Fin 4 :=")
A("  ![" + ", ".join("(%d, %d, %d)" % t for t in TRIPLES) + "]\n")
A(f"def secSample : Fin 4 → ℕ := {vec(secS)}")
A(f"def secInv : Fin 4 → Fin 4 → ℤ := {mat(secInv)}\n")
A("theorem secCheck : ∀ i j, ∑ k, jx i (secSample k) * secInv k j =")
A(f"    if i = j then {secD} else 0 := by")
A("  decide +kernel\n")
A(f"def prodSample : Fin 9 → ℕ := {vec(prodS)}")
A(f"def prodVal : Fin 9 → Fin 9 → ℤ := {mat(prodVal)}")
A(f"def prodInv : Fin 9 → Fin 9 → ℤ := {mat(prodInv)}\n")
A("theorem prodVal_check : ∀ i k, jq (pairs i).1 (pairs i).2 (prodSample k) = prodVal i k := by")
A("  decide +kernel\n")
A(f"theorem prodCheck : ∀ i j, ∑ k, prodVal i k * prodInv k j = if i = j then {prodD} else 0 := by")
A("  decide +kernel\n")
A(f"def cubSample : Fin 15 → ℕ := {vec(cubS)}")
A(f"def cubVal : Fin 15 → Fin 15 → ℤ :=\n  {mat(cubVal)}")
A(f"def cubInv : Fin 15 → Fin 15 → ℤ :=\n  {mat(cubInv)}\n")
A("theorem cubVal_check : ∀ i k,")
A("    cubeJet (triples i).1 (triples i).2.1 (triples i).2.2 (cubSample k) = cubVal i k := by")
A("  decide +kernel\n")
A(f"theorem cubCheck : ∀ i j, ∑ k, cubVal i k * cubInv k j = if i = j then {cubD} else 0 := by")
A("  decide +kernel\n")
A(f"theorem secSample_lt : ∀ k, secSample k < {S} := by decide")
A(f"theorem prodSample_lt : ∀ k, prodSample k < {S} := by decide")
A(f"theorem cubSample_lt : ∀ k, cubSample k < {S} := by decide\n")
A(f"end {NS}")
(outdir / "RankData.lean").write_text("\n".join(L) + "\n")


# ---------------------------------------------------------------- TensorData.lean
def sym(t):
    return sorted(set(permutations(t)))


def qname(t):
    return "q (" + ", ".join(str(i) for i in t) + ")"


def tsum(t):
    return " + ".join(qname(s) for s in sym(t))


def lin(cs, names):
    out = ""
    for c, n in zip(cs, names):
        if c == 0:
            continue
        a = abs(c)
        term = n if a == 1 else "%s * %s" % (a, n)
        if out == "":
            out = term if c > 0 else "-%s" % term
        else:
            out += (" + " if c > 0 else " - ") + term
    return out if out else "0"


cq = coeff(Qp, QPIV)
qlam_def = tsum(QPIV) if cq == 1 else "-(%s)" % tsum(QPIV)
qrho = []
for t in PAIRS:
    c = coeff(Qp, t)
    e = tsum(t)
    if c != 0:
        e += (" - " if c > 0 else " + ") + ("" if abs(c) == 1 else "%s * " % abs(c)) + "qlam q"
    qrho.append(e)
Mp = matrix(ZZ, [[coeff(f, t) for f in rels] for t in PIV3])
assert abs(Mp.det()) == DC
Minv = DC * Mp.inverse()
assert all(c in ZZ for c in Minv.list())
mult_names = ["cl0 q", "cl1 q", "cl2 q", "cl3 q", "clam q"]
mult_defs = []
for i in range(5):
    parts = [(Minv[i, j], "(" + tsum(t) + ")") for j, t in enumerate(PIV3) if Minv[i, j] != 0]
    mult_defs.append(lin([c for c, _ in parts], [n for _, n in parts]))
crho = []
for t in TRIPLES:
    cs = [-coeff(f, t) for f in rels]
    e = tsum(t) if DC == 1 else "%d * (%s)" % (DC, tsum(t))
    rest = lin(cs, mult_names)
    if rest != "0":
        e += " - " + rest[1:] if rest.startswith("-") else " + " + rest
    crho.append(e)
names = ["q%d%d%d" % t for t in product(range(4), repeat=3)]
Rq = PolynomialRing(QQ, names + ["y0", "y1", "y2", "y3"])
qv = dict(zip(product(range(4), repeat=3), Rq.gens()[:64]))
xx = Rq.gens()[64:]
form = sum(qv[t] * xx[t[0]] * xx[t[1]] * xx[t[2]] for t in qv)
Tp = vector(Rq, [sum(qv[s] for s in sym(t)) for t in PIV3])
mult = Minv.change_ring(Rq) * Tp
rem = DC * form - sum(mult[a] * xx[a] for a in range(4)) * Qp(*xx) - mult[4] * Cp(*xx)
tot = sum((DC * sum(qv[s] for s in sym(t))
           - sum(mult[i] * Rq(coeff(f, t)) for i, f in enumerate(rels)))
          * xx[t[0]] * xx[t[1]] * xx[t[2]] for t in TRIPLES)
assert rem == tot

L = []
A = L.append
A(f"import {NS}.SplitData")
A(f"import {NS}.RankData")
A("")
A("/-! Generated by certificates/opusbases/t1r5/forms.py. Reduction of a quadratic form modulo the")
A(f"canonical quadric `Q` (pivot `{monstr(QPIV)}`) and of `{DC}` times a cubic form modulo `x_a·Q` and")
A("`C` (pivots " + ", ".join("`%s`" % monstr(t) for t in PIV3) + "; the pivot minor has")
A(f"determinant `{DC}`, the smallest possible): the multipliers and the remainders on the monomials of")
A("`pairs` and `triples`. -/")
A("")
A(f"namespace {NS}")
A("")
A("open Split")
A("")
A("set_option maxHeartbeats 4000000")
A("")
A("variable {B : Type*} [CommRing B]")
A("")
A("/-- The multiplier of `Q` in the reduction of a quadratic form. -/")
A("def qlam (q : Fin 4 × Fin 4 → B) : B := %s" % qlam_def)
A("")
A("/-- The remainder of a quadratic form modulo `Q` on the monomials of `pairs`. -/")
A("def qrho (q : Fin 4 × Fin 4 → B) : Fin 9 → B :=\n  ![%s]" % ",\n    ".join(qrho))
A("")
A("theorem quad_decomp (q : Fin 4 × Fin 4 → B) (x : Fin 4 → B) :")
A("    ∑ p : Fin 4 × Fin 4, q p * (x p.1 * x p.2) = qlam q * Qf (x 0) (x 1) (x 2) (x 3) +")
A("      ∑ a : Fin 9, qrho q a * (x (pairs a).1 * x (pairs a).2) := by")
A("  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]")
A("  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, qrho, pairs, Matrix.cons_val_succ,")
A("    Matrix.cons_val_zero, qlam, Qf]")
A("  ring")
A("")
for i, n in enumerate(["cl0", "cl1", "cl2", "cl3", "clam"]):
    what = "`x_%d·Q`" % i if i < 4 else "`C`"
    A("/-- The multiplier of %s in the reduction of a cubic form. -/" % what)
    A("def %s (q : Fin 4 × Fin 4 × Fin 4 → B) : B :=\n  %s" % (n, mult_defs[i]))
    A("")
A("/-- The remainder of a cubic form modulo `x_a·Q`, `C` on the monomials of `triples`. -/")
A("def crho (q : Fin 4 × Fin 4 × Fin 4 → B) : Fin 15 → B :=\n  ![%s]" % ",\n    ".join(crho))
A("")
A("/-- The scale of the cubic reduction (the smallest determinant of a pivot minor). -/")
A("def cubScale : ℕ := %d" % DC)
A("")
A("theorem cub_decomp (q : Fin 4 × Fin 4 × Fin 4 → B) (x : Fin 4 → B) :")
A("    (cubScale : B) * ∑ p : Fin 4 × Fin 4 × Fin 4, q p * (x p.1 * x p.2.1 * x p.2.2) =")
A("      (cl0 q * x 0 + cl1 q * x 1 + cl2 q * x 2 + cl3 q * x 3) * Qf (x 0) (x 1) (x 2) (x 3) +")
A("        clam q * Cf (x 0) (x 1) (x 2) (x 3) +")
A("      ∑ a : Fin 15, crho q a * (x (triples a).1 * x (triples a).2.1 * x (triples a).2.2) := by")
A("  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]")
A("  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, crho, triples, Matrix.cons_val_succ,")
A("    Matrix.cons_val_zero, cl0, cl1, cl2, cl3, clam, Qf, Cf, cubScale]")
A("  push_cast")
A("  ring")
A("")
A(f"end {NS}")
A("")
(outdir / "TensorData.lean").write_text("\n".join(L))

print("coefficients:", list(zip(enum, cden)))
print("squares:", SQ)
print("PIV3 =", PIV3, " (det, max|D Minv|) =", best[0], " C =", Cp)
print("secD, prodD, cubD =", secD, prodD, cubD, " samples:", secS, prodS, cubS)
