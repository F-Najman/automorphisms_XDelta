"""X₀(98): forms, canonical coordinates, the ten quadrics, rank data.

Run from lean/ with `python3 -I -B certificates/opusbases/x98/forms.py` (Sage's Python). Writes
Paper60/OpusBases/X98/Data.lean and Paper60/OpusBases/X98/RankData.lean. Sage is used to find and
cross-check the data; every coefficient below the Sturm length is checked by the Lean kernel.

Forms (index of Γ₀(98) is 168, weight-four Sturm length 57):
* the six weight-two cusp eta quotients of level 98 (exponents at 1, 2, 7, 14, 49, 98)
    e₀ = η₇η₁₄η₄₉η₉₈, e₁ = η₂η₇η₁₄η₄₉, e₂ = η₁η₇η₁₄η₉₈, e₃ = η₁η₂η₇η₁₄,
    e₄ = η₁⁻¹η₂²η₇η₁₄η₄₉²η₉₈⁻¹, e₅ = η₁²η₂⁻¹η₇η₁₄η₄₉⁻¹η₉₈²;
  they span a six-dimensional subspace of S₂(Γ₀(98)) missing f(τ) − 2f(2τ), f = 49a;
* f = 49a from weight-one Eisenstein series (`X98.Eis`): with θ = E₁^{1,χ³}, χ³ = (·/7),
    588 f = −E₁² + 8E₁E₇ − 7E₇² − 392·A₁₄A₂₅,
  E_t = 14θ(tτ), A₁₄ = E₁^{χ,χ⁴}, A₂₅ = E₁^{χ²,χ⁵} (all four products have trivial character);
* f is a cusp form because f² = f·(−14e₀ − 3e₁ + 2e₂ + e₄) + C with C an integral combination of
  the products eᵢeⱼ (checked below the Sturm length).

Coordinates: y_j = Σᵢ YC j i · eᵢ + YF j · f (integral; table `YC`). They are the canonical
coordinates adapted to the singular sextic del Pezzo surface S ⊃ X₀(98) (certificates/opusbases/x98/
coords.sage): the nine quadrics Q₁, …, Q₉ of S are the binomial quadrics listed in `QUADS`, the
vertex of S is e₀ = (1, 0, …, 0), and the flag ker n ⊂ ker n² ⊂ ker n³ ⊂ H* is a coordinate flag.
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import sys

from sage.all import (QQ, ZZ, CuspForms, Gamma0, PowerSeriesRing, matrix, vector, divisors,
                      PolynomialRing)

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step  # noqa: E402

NS = "Paper60.OpusBases.X98"
N = 98
DIVS = [1, 2, 7, 14, 49, 98]
ETA = [[0, 0, 1, 1, 1, 1],      # e₀ = η₇η₁₄η₄₉η₉₈
       [0, 1, 1, 1, 1, 0],      # e₁ = η₂η₇η₁₄η₄₉
       [1, 0, 1, 1, 0, 1],      # e₂ = η₁η₇η₁₄η₉₈
       [1, 1, 1, 1, 0, 0],      # e₃ = η₁η₂η₇η₁₄
       [-1, 2, 1, 1, 2, -1],    # e₄
       [2, -1, 1, 1, -1, 2]]    # e₅
NE = len(ETA)
INDEX = 168
S = 4 * INDEX // 12 + 1          # 57
P = S - 1                        # eta jets certified for n ≤ 56
assert S == 57

# y_j = Σ_i YC[j][i] e_i + YF[j] f
YC = [[280000, -204215, -543015, 0, -32805, -651605],
      [-53200, 88740, 180140, -3600, 29380, 140780],
      [0, 36936, 77976, 0, 5832, 54872],
      [0, 6768, 11248, 0, 1296, 5776],
      [-5600, 16120, 25720, -800, 5640, 15240],
      [0, -1184, -1504, 0, -288, -608],
      [0, 192, 192, 0, 64, 64]]
YF = [0, -11200, 0, 0, -1600, 0, 0]

# f² = f · Σ GA_i e_i + Σ CB_(i,j) e_i e_j
GA = [-14, -3, 2, 0, 1, 0]
CB = {(0, 0): -49, (0, 1): -28, (0, 2): 14, (0, 3): 6, (0, 4): 7, (0, 5): 28, (1, 1): -6,
      (1, 3): 1, (1, 4): 2, (1, 5): 19, (2, 3): 4}

# The ten quadrics in the coordinates y (twice the symmetric matrix: x_i² ↦ 2 at (i, i)).
R = PolynomialRing(QQ, [f"x{i}" for i in range(7)])
x0, x1, x2, x3, x4, x5, x6 = R.gens()
QC0 = None   # computed below from the coefficient tables (the unique quadric with no Q_S pivot)
QUADS = [QC0,
         x1**2 - 5 * x1 * x2 + 5 * x2**2 - x0 * x3,
         x1 * x3 - x2 * x4,
         5 * x2 * x3 + x1 * x4 - 5 * x2 * x4 + x0 * x5,
         x3**2 + x2 * x5,
         x3 * x4 + x1 * x5,
         x4**2 + 5 * x1 * x5 - 5 * x2 * x5 - x0 * x6,
         x3 * x5 + x2 * x6,
         x4 * x5 + x1 * x6,
         x5**2 - x3 * x6]
MONS = [(a, b) for a in range(7) for b in range(a, 7)]
PIVOTS = [(0, 0), (0, 3), (1, 3), (0, 5), (3, 3), (3, 4), (0, 6), (3, 5), (4, 5), (3, 6)]
PAIRS = [m for m in MONS if m not in PIVOTS]
assert len(PAIRS) == 18
X = R.gens()


def coef(q, a, b):
    return ZZ(q.monomial_coefficient(X[a] * X[b]))


def cusp_orders(e):
    return [Fraction(N, 24) * sum(Fraction(gcd(c, d) ** 2 * a, gcd(c, N // c) * c * d)
                                  for d, a in zip(DIVS, e)) for c in DIVS]


def lean_order(e, c):
    return sum(Fraction(gcd(d, c) ** 2 * a, 24 * d) for d, a in zip(DIVS, e))


for e in ETA:
    assert sum(e) == 4
    assert sum(d * a for d, a in zip(DIVS, e)) % 24 == 0
    assert sum((N // d) * a for d, a in zip(DIVS, e)) % 24 == 0
    assert all(v > 0 for v in cusp_orders(e))
    assert all(lean_order(e, c) > 0 for c in DIVS)
    sq = 1
    for d, a in zip(DIVS, e):
        sq *= Fraction(d) ** a
    assert sq.denominator == 1 and ZZ(sq.numerator).is_square()
orders = [sum(d * a for d, a in zip(DIVS, e)) // 24 for e in ETA]


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def mat(Mx):
    return "![" + ", ".join(vec(row) for row in Mx) + "]"


def conv(x, z):
    return [sum(x[k] * z[n - k] for k in range(n + 1)) for n in range(S)]


# ---- ℤ[ω] arithmetic, as in Paper60.L21 (pairs (a, b) ↦ a + bω, ω² = −1 − ω)
ZPW = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
DLN = [0, 0, 2, 1, 4, 5, 3]


def zpw(m):
    return ZPW[m % 6]


def chiw(j, d):
    return (0, 0) if d % 7 == 0 else zpw(j * DLN[d % 7])


def wadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def wmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def wsum(items):
    s = (0, 0)
    for it in items:
        s = wadd(s, it)
    return s


def tabE(j, t, n):
    if n == 0:
        return wsum([(-a * c[0], -a * c[1]) for a in range(7) for c in [chiw(j, a)]])
    if n % t == 0:
        s = wsum([chiw(j, d) for d in divisors(n // t)])
        return (14 * s[0], 14 * s[1])
    return (0, 0)


def tabA(a, b, n):
    if n == 0:
        return (0, 0)
    return wsum([wmul(chiw(a, n // d), chiw(b, d)) for d in divisors(n)])


def wconv(x, z):
    return [wsum([wmul(x[k], z[n - k]) for k in range(n + 1)]) for n in range(S)]


lE1 = [tabE(3, 1, n) for n in range(S)]
lE7 = [tabE(3, 7, n) for n in range(S)]
lA = [tabA(1, 4, n) for n in range(S)]
lB = [tabA(2, 5, n) for n in range(S)]
lP = [wconv(lE1, lE1), wconv(lE1, lE7), wconv(lE7, lE7), wconv(lA, lB)]
comb = [(-lP[0][n][0] + 8 * lP[1][n][0] - 7 * lP[2][n][0] - 392 * lP[3][n][0],
         -lP[0][n][1] + 8 * lP[1][n][1] - 7 * lP[2][n][1] - 392 * lP[3][n][1]) for n in range(S)]
f49 = CuspForms(Gamma0(49), 2).newforms('a')[0]
jF = [ZZ(f49[n]) for n in range(S)]
assert all(c == (588 * jF[n], 0) for n, c in enumerate(comb))

# ---- eta jets (Euler certificates through q^P)
data = f"""import Paper60.SectionSeven.ResidualPackedEta
import Paper60.OpusBases.X98.Eis
import Paper60.OpusBases.X98.QData

/-! Generated by certificates/opusbases/x98/forms.py. The six eta quotients `e₀ = η₇η₁₄η₄₉η₉₈`,
`e₁ = η₂η₇η₁₄η₄₉`, `e₂ = η₁η₇η₁₄η₉₈`, `e₃ = η₁η₂η₇η₁₄`, `e₄ = η₁⁻¹η₂²η₇η₁₄η₄₉²η₉₈⁻¹`,
`e₅ = η₁²η₂⁻¹η₇η₁₄η₄₉⁻¹η₉₈²` on Γ₀(98) with their q-expansions through `q^{P}` (Euler
certificates); the `ℤ[ω]` tables of the weight-one series `E₁`, `E₇`, `A₁₄`, `A₂₅` of `X98.Eis`
and of the four products, and the newform `f = 49a` with `588 f = −E₁² + 8E₁E₇ − 7E₇² − 392A₁₄A₂₅`;
the identity `f² = f·(−14e₀ − 3e₁ + 2e₂ + e₄) + Σ CB_ij eᵢeⱼ`; the coordinate tables
`y_j = Σᵢ YC j i · eᵢ + YF j · f`, the 28 products `y_a y_b` and the ten quadrics, all below the
weight-four Sturm length {S}. -/

namespace {NS}
open Paper60.SectionSeven.Residual
open PowerSeries

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exponents of `e₀, …, e₅` at the divisors of 98. -/
def etaExponent (i : Fin {NE}) (d : ℕ) : ℤ :=
  match d with
"""
for d, col in zip(DIVS, zip(*ETA)):
    data += f"  | {d} => {vec(col)} i\n"
data += f"""  | _ => 0

def etaOrder : Fin {NE} → ℕ := {vec(orders)}

theorem eta_order_infinity :
    ∀ i : Fin {NE}, ∑ d ∈ ({N} : ℕ).divisors, (d : ℤ) * etaExponent i d = 24 * (etaOrder i : ℤ) := by
  decide +kernel

noncomputable def etaSeries (i : Fin {NE}) : PowerSeries ℤ :=
  etaEulerSeries {N} (etaExponent i) (etaOrder i)

private def ds : List ℕ := [{",".join(map(str, DIVS))}]
"""
final = []
jets = []
for i, e in enumerate(ETA):
    row = [int(j == orders[i]) for j in range(P + 1)]
    names = [f"(jetMonomial (etaOrder {i}))"]
    chks = []
    for j, (d, pos) in enumerate([(d, a > 0) for d, a in zip(DIVS, e) for _ in range(abs(a))]):
        row = euler_step(row, d, pos)
        names.append(f"eta{i}_{j}")
        a, b = names[-2:] if pos else names[-2:][::-1]
        data += f"""private def {names[-1]} : PackedJet := {packed_jet(row)}
private theorem etaCheck{i}_{j} : ∀ n : Fin {P + 1}, sparseCoefficient {d} {a} n = {b} n := by
  decide +kernel
"""
        chks.extend(["by decide", f"etaCheck{i}_{j}"])
    data += f"""private theorem etaRow{i} (n : ℕ) (hn : n ≤ {P}) :
    coeff n (etaSeries {i}) = {names[-1]} n :=
  etaCoeff_of_stages (precision := {P}) (N := {N}) (by decide)
    ds (etaExponent {i}) (etaOrder {i}) (by decide) (by decide)
    [{", ".join(names[1:-1])}] {names[-1]} ⟨{", ".join(chks)}, trivial⟩ n hn

"""
    final.append(names[-1])
    jets.append(row[:S])
data += f"""def etaJet : Fin {NE} → ℕ → ℤ := {vec(final)}

theorem etaJet_coeff (i : Fin {NE}) (n : ℕ) (hn : n ≤ {P}) : coeff n (etaSeries i) = etaJet i n := by
  fin_cases i
""" + "".join(f"  · exact etaRow{i} _ hn\n" for i in range(NE)) + "\n"

# cross-check the eta jets with Sage
Rq = PowerSeriesRing(QQ, 'q', default_prec=S + 5)
qq = Rq.gen()


def eta_sage(e):
    from sage.modular.etaproducts import qexp_eta
    f = Rq(1)
    for d, a in zip(DIVS, e):
        if a:
            f = f * Rq(qexp_eta(ZZ[['q']], S // d + 2)(qq ** d).add_bigoh(S + 5)) ** a
    o = sum(d * a for d, a in zip(DIVS, e)) // 24
    return [ZZ(c) for c in (f * qq ** o).padded_list(S)]


for i, e in enumerate(ETA):
    assert jets[i] == eta_sage(e)


def arr(name, v):
    return (f"def {name}Data : Array ℤ := #[{', '.join(map(str, v))}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n\n")


def warr(name, v):
    return f"def {name} : List (ℤ × ℤ) := [{', '.join(f'({a}, {b})' for a, b in v)}]\n\n"


data += f"""/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

/-- Lookup in a list of `ℤ[ω]` coefficients. -/
def gd (l : List (ℤ × ℤ)) (n : ℕ) : ℤ × ℤ := l.getD n 0

/-- Cauchy product in `ℤ[ω]`. -/
def wconv (a b : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, L21.wmul (a p.1) (b p.2)

"""
for i in range(NE):
    data += arr(f"je{i}", jets[i])
data += f"""/-- The eta jets as arrays. -/
def je : Fin {NE} → ℕ → ℤ := {vec(f"je{i}" for i in range(NE))}

theorem je_check : ∀ (i : Fin {NE}) (n : Fin {S}), etaJet i n = je i n := by
  decide +kernel

"""
data += warr("lE1", lE1) + warr("lE7", lE7) + warr("lA", lA) + warr("lB", lB)
for k in range(4):
    data += warr(f"lP{k}", lP[k])
data += arr("jF", jF)
data += f"""theorem chk_E1 : ∀ n < {S}, L21.tabE 3 1 n = gd lE1 n := by decide +kernel
theorem chk_E7 : ∀ n < {S}, L21.tabE 3 7 n = gd lE7 n := by decide +kernel
theorem chk_A : ∀ n < {S}, tabA 1 4 n = gd lA n := by decide +kernel
theorem chk_B : ∀ n < {S}, tabA 2 5 n = gd lB n := by decide +kernel
theorem chk_P0 : ∀ n < {S}, wconv (gd lE1) (gd lE1) n = gd lP0 n := by decide +kernel
theorem chk_P1 : ∀ n < {S}, wconv (gd lE1) (gd lE7) n = gd lP1 n := by decide +kernel
theorem chk_P2 : ∀ n < {S}, wconv (gd lE7) (gd lE7) n = gd lP2 n := by decide +kernel
theorem chk_P3 : ∀ n < {S}, wconv (gd lA) (gd lB) n = gd lP3 n := by decide +kernel

/-- `588 f = −E₁² + 8E₁E₇ − 7E₇² − 392 A₁₄A₂₅`. -/
theorem chk_F : ∀ n < {S}, -gd lP0 n + 8 • gd lP1 n - 7 • gd lP2 n - 392 • gd lP3 n =
    (588 * jF n, 0) := by
  decide +kernel

/-- `f² = f · Σ GA_i eᵢ + Σ CB_ij eᵢeⱼ`. -/
def GA : Fin {NE} → ℤ := {vec(GA)}

def jG (n : ℕ) : ℤ := ∑ i, GA i * je i n

"""
CBL = sorted(CB.items())
data += "def jC (n : ℕ) : ℤ :=\n  " + " + ".join(
    f"({c}) * conv (je {i}) (je {j}) n" for (i, j), c in CBL) + "\n\n"
jG = [sum(GA[i] * jets[i][n] for i in range(NE)) for n in range(S)]
jCv = [sum(c * conv(jets[i], jets[j])[n] for (i, j), c in CBL) for n in range(S)]
assert conv(jF, jF) == [a + b for a, b in zip(conv(jF, jG), jCv)]
data += f"""theorem sq_check : ∀ n : Fin {S}, conv jF jF n = conv jF jG n + jC n := by
  decide +kernel

/-- `y_j = Σᵢ YC j i · eᵢ + YF j · f`. -/
def YC : Fin 7 → Fin {NE} → ℤ := {mat(YC)}

def YF : Fin 7 → ℤ := {vec(YF)}

"""
y = [[sum(YC[j][i] * jets[i][n] for i in range(NE)) + YF[j] * jF[n] for n in range(S)]
     for j in range(7)]
# the y_j are a basis of S₂(Γ₀(98))
Sb = CuspForms(Gamma0(98), 2).q_expansion_basis(S)
Bs = matrix(QQ, [f.padded_list(S) for f in Sb])
assert matrix(QQ, y).row_space() == Bs.row_space()
for j in range(7):
    data += arr(f"jy{j}", y[j])
data += f"""def jy : Fin 7 → ℕ → ℤ := {vec(f"jy{j}" for j in range(7))}

theorem y_check : ∀ (j : Fin 7) (n : Fin {S}), ∑ i, YC j i * je i n + YF j * jF n = jy j n := by
  decide +kernel

"""
jq = {(a, b): conv(y[a], y[b]) for (a, b) in MONS}


def q2(a, b):
    return jq[(min(a, b), max(a, b))]


# the space of quadrics vanishing on the coefficient tables (dimension 10)
Mq = matrix(QQ, [q2(a, b) for (a, b) in MONS])
Kq = Mq.left_kernel()
assert Kq.dimension() == 10
for q in QUADS[1:]:
    assert vector(QQ, [coef(q, a, b) for (a, b) in MONS]) in Kq
# q_C: the quadric with zero coefficient at the pivots of Q₁, …, Q₉
piv_idx = [MONS.index(m) for m in PIVOTS[1:]]
Kc = Kq.intersection((QQ ** len(MONS)).subspace([vector(QQ, [int(i == j) for j in range(len(MONS))])
                                                   for i in range(len(MONS)) if i not in piv_idx]))
assert Kc.dimension() == 1
vC = Kc.basis()[0]
vC = vC * vC.denominator()
gC = 0
for c in vC:
    gC = gcd(gC, int(c))
vC = vC / gC
if vC[MONS.index((0, 0))] < 0:
    vC = -vC
QC0 = sum(ZZ(c) * X[a] * X[b] for c, (a, b) in zip(vC, MONS))
QUADS[0] = QC0
for k, q in enumerate(QUADS):
    for j, (a, b) in enumerate(PIVOTS):
        c = coef(q, a, b)
        assert (c != 0) == (j == k), (k, j)
print("q_C =", QC0)


for q in QUADS:
    assert all(sum(coef(q, a, b) * q2(a, b)[n] for (a, b) in MONS) == 0 for n in range(S))
for (a, b), v in jq.items():
    data += arr(f"jq{a}{b}", v)
jqm = [[f"jq{min(a, b)}{max(a, b)}" for b in range(7)] for a in range(7)]
data += f"""/-- The products `y_a y_b`, as a symmetric matrix of tables. -/
def jq : Fin 7 → Fin 7 → ℕ → ℤ :=
  {mat(jqm)}

theorem jq_check : ∀ (a b : Fin 7) (n : Fin {S}), conv (jy a) (jy b) n = jq a b n := by
  decide +kernel

"""




def hess(q):
    return [[(2 if a == b else 1) * coef(q, min(a, b), max(a, b)) for b in range(7)] for a in range(7)]


QZ = [hess(q) for q in QUADS]
for k in range(10):
    assert all(sum(QZ[k][a][b] * q2(a, b)[n] for a in range(7) for b in range(7)) == 0
               for n in range(S))
data += f"""/-- **The ten quadrics** vanish on the coefficient tables below the Sturm length. -/
theorem quad_check : ∀ (k : Fin 10) (n : Fin {S}), ∑ a, ∑ b, QZ k a b * jq a b n = 0 := by
  decide +kernel

"""
data += f"end {NS}\n"
(root / "Paper60/OpusBases/X98/Data.lean").write_text(data)

# ---- QData: the ten quadrics (Hessians), pivots, kept monomials
PV = [QZ[k][PIVOTS[k][0]][PIVOTS[k][1]] for k in range(10)]
qdata = f"""import Mathlib

/-! Generated by certificates/opusbases/x98/forms.py. The ten canonical quadrics of X₀(98) in
the coordinates `y₀, …, y₆` of `X98.Data`, as Hessian matrices `QZ k` (`x_a x_b ↦ 1` at `(a, b)` and
`(b, a)` for `a ≠ b`, `x_a² ↦ 2`). `QZ 0` is the residual quadric `q_C`; `QZ 1, …, QZ 9` span the
quadrics of the singular sextic del Pezzo surface `S`:

  `x₁² − 5x₁x₂ + 5x₂² − x₀x₃, x₁x₃ − x₂x₄, 5x₂x₃ + x₁x₄ − 5x₂x₄ + x₀x₅, x₃² + x₂x₅, x₃x₄ + x₁x₅,
   x₄² + 5x₁x₅ − 5x₂x₅ − x₀x₆, x₃x₅ + x₂x₆, x₄x₅ + x₁x₆, x₅² − x₃x₆`.

Each quadric has a pivot monomial `piv k` occurring in no other quadric (with Hessian entry
`pvZ k`); `pairs` lists the eighteen other monomials. -/

namespace {NS}

open Matrix

/-- The Hessians of the ten quadrics. -/
def QZ : Fin 10 → Matrix (Fin 7) (Fin 7) ℤ :=
  ![{", ".join("!![" + "; ".join(", ".join(map(str, row)) for row in Q) + "]" for Q in QZ)}]

/-- The pivot monomial of each quadric. -/
def piv : Fin 10 → Fin 7 × Fin 7 :=
  ![{", ".join(f"({a}, {b})" for (a, b) in PIVOTS)}]

/-- The Hessian entry of each quadric at its pivot. -/
def pvZ : Fin 10 → ℤ := {vec(PV)}

/-- The eighteen quadratic monomials kept (all but the ten pivots). -/
def pairs : Fin 18 → Fin 7 × Fin 7 :=
  ![{", ".join(f"({a}, {b})" for (a, b) in PAIRS)}]

theorem QZ_symm : ∀ k, (QZ k)ᵀ = QZ k := by decide +kernel

theorem QZ_piv : ∀ k l, QZ k (piv l).1 (piv l).2 = if k = l then pvZ l else 0 := by decide +kernel

theorem pvZ_ne : ∀ k, pvZ k ≠ 0 := by decide +kernel

/-- Every monomial `x_i x_j`, `i ≤ j`, is a pivot or one of the `pairs`. -/
theorem cover : ∀ i j : Fin 7, i ≤ j → (∃ l, piv l = (i, j)) ∨ ∃ a, pairs a = (i, j) := by
  decide +kernel

end {NS}
"""
(root / "Paper60/OpusBases/X98/QData.lean").write_text(qdata)


# ---- rank certificates


def inverse(Mx):
    n = len(Mx)
    Aug = [[Fraction(v) for v in row] + [Fraction(int(i == j)) for j in range(n)]
           for i, row in enumerate(Mx)]
    for c in range(n):
        p = next((r for r in range(c, n) if Aug[r][c] != 0), None)
        assert p is not None
        Aug[c], Aug[p] = Aug[p], Aug[c]
        piv = Aug[c][c]
        Aug[c] = [v / piv for v in Aug[c]]
        for r in range(n):
            if r != c and Aug[r][c] != 0:
                g = Aug[r][c]
                Aug[r] = [v - g * w for v, w in zip(Aug[r], Aug[c])]
    return [row[n:] for row in Aug]


def certificate(rows, start):
    k = len(rows)
    cols, basis = [], []
    for s in range(start, S):
        v = [Fraction(int(row[s])) for row in rows]
        for piv, w in basis:
            if v[piv] != 0:
                g = v[piv] / w[piv]
                v = [a - g * b for a, b in zip(v, w)]
        nz = next((i for i in range(k) if v[i] != 0), None)
        if nz is not None:
            basis.append((nz, v))
            cols.append(s)
        if len(cols) == k:
            break
    assert len(cols) == k, "no certificate"
    Pm = [[int(row[s]) for s in cols] for row in rows]
    inv = inverse(Pm)
    d = lcm(*[v.denominator for row in inv for v in row])
    Inv = [[int(v * d) for v in row] for row in inv]
    for i in range(k):
        for j in range(k):
            assert sum(Pm[i][t] * Inv[t][j] for t in range(k)) == (d if i == j else 0)
    return cols, Pm, Inv, d


secS, secVal, secInv, secD = certificate(y, 1)
prodS, prodVal, prodInv, prodD = certificate([q2(a, b) for a, b in PAIRS], 2)

rank = f"""import {NS}.Data

/-! Generated by certificates/opusbases/x98/forms.py. Sample coefficients and integral inverses
for the seven forms `yᵢ` and the eighteen products `y_a y_b` in `pairs` (all quadratic monomials
except the pivots `x₀², x₀x₃, x₁x₃, x₀x₅, x₃², x₃x₄, x₀x₆, x₃x₅, x₄x₅, x₃x₆` of the ten quadrics).
The kernel checks the sample values and both inverses. -/
namespace {NS}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def secSample : Fin 7 → ℕ := {vec(secS)}
def secVal : Fin 7 → Fin 7 → ℤ := {mat(secVal)}
def secInv : Fin 7 → Fin 7 → ℤ := {mat(secInv)}

theorem secVal_check : ∀ i k, jy i (secSample k) = secVal i k := by
  decide +kernel

theorem secCheck : ∀ i j, ∑ k, secVal i k * secInv k j = if i = j then {secD} else 0 := by
  decide +kernel

def prodSample : Fin 18 → ℕ := {vec(prodS)}
def prodVal : Fin 18 → Fin 18 → ℤ :=
  {mat(prodVal)}
def prodInv : Fin 18 → Fin 18 → ℤ :=
  {mat(prodInv)}

theorem prodVal_check : ∀ i k, jq (pairs i).1 (pairs i).2 (prodSample k) = prodVal i k := by
  decide +kernel

theorem prodCheck : ∀ i j, ∑ k, prodVal i k * prodInv k j = if i = j then {prodD} else 0 := by
  decide +kernel

theorem secSample_lt : ∀ k, secSample k < {S} := by decide
theorem prodSample_lt : ∀ k, prodSample k < {S} := by decide

end {NS}
"""
(root / "Paper60/OpusBases/X98/RankData.lean").write_text(rank)
print("ok sec", secS, secD, "prod", prodS, prodD)
print("max |prodInv|", max(abs(v) for row in prodInv for v in row))
print("max |jq|", max(abs(v) for vv in jq.values() for v in vv))
