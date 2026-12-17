"""X₀(60): seven weight-two eta quotients, the canonical coordinates and the ten quadrics.

Run from lean/ with `python3 -I -B certificates/opusbases/x60/forms.py`. Writes
Paper60/OpusBases/X60/Data.lean (Euler certificates for the seven eta quotients, the coordinate
tables of the echelon basis y₀, …, y₆ of S₂(Γ₀(60)), the 28 products y_a y_b, and kernel checks of
the products and of the ten quadrics below the weight-four Sturm length 49) and
Paper60/OpusBases/X60/RankData.lean (sample coefficients and integral inverses for the seven forms
and the eighteen products in `pairs`).

Eta quotients (exponents at 1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60):
  e₀ = η₄η₁₂η₂₀η₆₀, e₁ = η₆η₁₀η₁₂η₂₀, e₂ = η₆²η₃₀², e₃ = η₃η₄η₅η₆₀, e₄ = η₃η₅η₆η₁₀,
  e₅ = η₂η₆η₁₀η₃₀, e₆ = η₁η₃η₅η₁₅.
They are cusp forms of weight two on Γ₀(60) with trivial character (Ligozat). The echelon basis
y_k = q^(k+1) + O(q⁸) of S₂(Γ₀(60)) (Sage's `CuspForms(Gamma0(60), 2).basis()`) is
  y₃ = e₀, y₁ = e₁, y₂ = e₂, y₅ = e₁ − e₀ − e₅, y₆ = e₂ − e₁ + e₀ + e₅ − e₃,
  y₀ = e₄ + 2e₂ + e₅ − e₁ + 2e₀ − 2e₃, y₄ = e₆ − e₄ − e₂ + 2e₃ + e₁,
so e₅ = y₁ − y₃ − y₅. The denominator e₅ has order exactly two at each of the twelve cusps, so the
ratios yᵢ/e₅ have at most simple poles at the cusps and D = (sum of the cusps) has degree
12 = 2g − 2 (g = 7; X₀(60) has no elliptic points).
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import sys

root = Path.cwd()
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step  # noqa: E402

NS = "Paper60.OpusBases.X60"
N = 60
DIVS = [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
ETA = [[0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1],    # e₀ = η₄η₁₂η₂₀η₆₀
       [0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0],    # e₁ = η₆η₁₀η₁₂η₂₀
       [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0],    # e₂ = η₆²η₃₀²
       [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1],    # e₃ = η₃η₄η₅η₆₀
       [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],    # e₄ = η₃η₅η₆η₁₀
       [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],    # e₅ = η₂η₆η₁₀η₃₀ (denominator)
       [1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0]]    # e₆ = η₁η₃η₅η₁₅
NE = len(ETA)
DEN = 5
INDEX = 144                     # [SL₂(ℤ) : Γ₀(60)] = 60 · (3/2) · (4/3) · (6/5)
S = 4 * INDEX // 12 + 1         # Sturm length in weight 4 (49)
P = S                           # eta jets are certified for n ≤ P
assert S == 49

# y_j = Σ_i YC[j][i] e_i
YC = [[2, -1, 2, -2, 1, 1, 0],
      [0, 1, 0, 0, 0, 0, 0],
      [0, 0, 1, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0],
      [0, 1, -1, 2, -1, 0, 1],
      [-1, 1, 0, 0, 0, -1, 0],
      [1, -1, 1, -1, 0, 1, 0]]

# The ten quadrics Q_k = Σ c · x_a x_b (in the order of the paper / Sage), as (c, (a, b)).
QUADS = [
    [(-1, (1, 1)), (1, (0, 2)), (1, (3, 5)), (-1, (2, 6)), (-1, (4, 6)), (1, (6, 6))],
    [(-1, (1, 2)), (1, (0, 3)), (1, (1, 6)), (-2, (3, 6))],
    [(-1, (2, 2)), (1, (0, 4)), (-1, (3, 5)), (1, (5, 5)), (1, (2, 6)), (-1, (4, 6)),
     (-2, (6, 6))],
    [(-1, (2, 3)), (-1, (3, 4)), (1, (0, 5)), (-2, (5, 6))],
    [(-1, (3, 3)), (1, (0, 6)), (1, (2, 6)), (-1, (4, 6)), (-1, (6, 6))],
    [(-1, (2, 2)), (1, (1, 3)), (-1, (3, 5)), (2, (2, 6)), (-1, (6, 6))],
    [(-1, (2, 3)), (1, (1, 4)), (-1, (3, 4)), (1, (1, 6))],
    [(-1, (3, 3)), (1, (1, 5)), (-1, (3, 5))],
    [(-1, (3, 3)), (1, (2, 4)), (-1, (3, 5)), (1, (5, 5)), (1, (2, 6)), (-1, (4, 6)),
     (-1, (6, 6))],
    [(-1, (3, 4)), (1, (2, 5)), (-1, (3, 6)), (-1, (5, 6))],
]
PIVOTS = [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)]
PAIRS = [(0, 0), (0, 1), (1, 1), (1, 2), (1, 6), (2, 2), (2, 3), (2, 6), (3, 3), (3, 4), (3, 5),
         (3, 6), (4, 4), (4, 5), (4, 6), (5, 5), (5, 6), (6, 6)]
MONS = [(a, b) for a in range(7) for b in range(a, 7)]
assert sorted(PAIRS + PIVOTS) == MONS and len(PAIRS) == 18
for k, q in enumerate(QUADS):
    assert all(a <= b for _, (a, b) in q) and len({m for _, m in q}) == len(q)
    assert (1, PIVOTS[k]) in q
    assert all(PIVOTS[k] not in [m for _, m in q2] for j, q2 in enumerate(QUADS) if j != k)


def cusp_orders(e):
    """Orders at the cusps 1/c, c ∣ 60, in the local parameter (Ligozat)."""
    return [Fraction(N, 24) * sum(Fraction(gcd(c, d) ** 2 * a, gcd(c, N // c) * c * d)
                                  for d, a in zip(DIVS, e)) for c in DIVS]


def lean_order(e, c):
    """`etaQuotientOrder 60 e c` of Tau Ceti: Σ_δ gcd(δ, c)² r_δ / (24 δ)."""
    return sum(Fraction(gcd(d, c) ** 2 * a, 24 * d) for d, a in zip(DIVS, e))


for e in ETA:
    assert sum(e) == 4
    assert sum(d * a for d, a in zip(DIVS, e)) % 24 == 0
    assert sum((N // d) * a for d, a in zip(DIVS, e)) % 24 == 0
    assert all(v > 0 for v in cusp_orders(e))
    assert all(lean_order(e, c) > 0 for c in DIVS)
    sq = 1
    for d, a in zip(DIVS, e):
        sq *= d ** a
    assert round(sq ** 0.5) ** 2 == sq          # trivial character
# The denominator has order two at every cusp; this is the `check` of X60/Poles.lean.
assert cusp_orders(ETA[DEN]) == [2] * 12
for a in range(N):
    assert Fraction(N // gcd(N, a * a)) * lean_order(ETA[DEN], gcd(N, a)) == 2
# Γ₀(60) has twelve cusps.
assert sum(sum(1 for u in range(gcd(g, N // g)) if gcd(u, gcd(g, N // g)) == 1)
           for g in DIVS) == 12
orders = [sum(d * a for d, a in zip(DIVS, e)) // 24 for e in ETA]
assert orders == [4, 2, 3, 3, 1, 2, 1]


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def mat(Mx):
    return "![" + ", ".join(vec(row) for row in Mx) + "]"


def conv(x, z):
    return [sum(x[k] * z[n - k] for k in range(n + 1)) for n in range(S)]


# ---- eta jets (Euler certificates through q^P)
jets = []
data = f"""import Paper60.SectionSeven.ResidualPackedEta

/-! Generated by certificates/opusbases/x60/forms.py. The seven eta quotients `e₀ = η₄η₁₂η₂₀η₆₀`,
`e₁ = η₆η₁₀η₁₂η₂₀`, `e₂ = η₆²η₃₀²`, `e₃ = η₃η₄η₅η₆₀`, `e₄ = η₃η₅η₆η₁₀`, `e₅ = η₂η₆η₁₀η₃₀`,
`e₆ = η₁η₃η₅η₁₅` on Γ₀(60) with their q-expansions through `q^{P}` (Euler certificates); the
coordinate tables of the echelon basis `y₀, …, y₆` of `S₂(Γ₀(60))` (`y_k = q^(k+1) + O(q⁸)`) with
`y_j = Σᵢ YC j i · eᵢ`; the 28 products `y_a y_b`; and the ten quadrics `Q₀, …, Q₉` on the tables
below the weight-four Sturm length {S}. -/

namespace {NS}
open Paper60.SectionSeven.Residual
open PowerSeries

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exponents of `e₀, …, e₆` at the divisors of 60. -/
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

# ---- the echelon basis
y = [[sum(YC[j][i] * jets[i][n] for i in range(NE)) for n in range(S)] for j in range(7)]
# Sage: CuspForms(Gamma0(60), 2).basis(), first fourteen coefficients.
SAGE = [[0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -2, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, -2],
        [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0],
        [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0]]
assert [r[:14] for r in y] == SAGE
# The denominator in the basis: e₅ = y₁ − y₃ − y₅.
assert jets[DEN] == [y[1][n] - y[3][n] - y[5][n] for n in range(S)]

jq = {(a, b): conv(y[a], y[b]) for (a, b) in MONS}


def q2(a, b):
    return jq[(min(a, b), max(a, b))]


for q in QUADS:
    assert all(sum(c * q2(*m)[n] for c, m in q) == 0 for n in range(S))


def arr(name, v):
    return (f"def {name}Data : Array ℤ := #[{', '.join(map(str, v))}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n\n")


def term(c, s):
    if c == 1:
        return f" + {s}"
    if c == -1:
        return f" - {s}"
    return f" + {c} * {s}" if c > 0 else f" - {-c} * {s}"


def lin(terms):
    s = "".join(terms)
    return s[3:] if s.startswith(" + ") else "-" + s[3:]


data += f"""/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

/-- `y_j = Σᵢ YC j i · eᵢ`. -/
def YC : Fin 7 → Fin 7 → ℤ := {mat(YC)}

"""
for j in range(7):
    data += arr(f"jy{j}", y[j])
data += f"""def jy : Fin 7 → ℕ → ℤ := {vec(f"jy{j}" for j in range(7))}

theorem y_check : ∀ (j : Fin 7) (n : Fin {S}), ∑ i, YC j i * etaJet i n = jy j n := by
  decide +kernel

/-- `y_j = q^(j+1) + O(q⁸)`. -/
theorem echelon_check : ∀ (j : Fin 7) (n : Fin 8), jy j n = if (n : ℕ) = j + 1 then 1 else 0 := by
  decide +kernel

"""
for (a, b), v in jq.items():
    data += arr(f"jq{a}{b}", v)
jqm = [[f"jq{min(a, b)}{max(a, b)}" for b in range(7)] for a in range(7)]
data += f"""/-- The products `y_a y_b`, as a symmetric matrix of tables. -/
def jq : Fin 7 → Fin 7 → ℕ → ℤ :=
  {mat(jqm)}

theorem jq_check : ∀ (a b : Fin 7) (n : Fin {S}), conv (jy a) (jy b) n = jq a b n := by
  decide +kernel

"""
for k, q in enumerate(QUADS):
    data += f"""theorem quad_check{k} : ∀ n : Fin {S}, {lin(term(c, f"jq {a} {b} n") for c, (a, b) in q)} = 0 := by
  decide +kernel

"""
data += f"end {NS}\n"
(root / "Paper60/OpusBases/X60/Data.lean").write_text(data)

# ---- rank certificates


def inverse(M):
    n = len(M)
    Aug = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
           for i, row in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if Aug[r][c] != 0), None)
        if p is None:
            return None
        Aug[c], Aug[p] = Aug[p], Aug[c]
        piv = Aug[c][c]
        Aug[c] = [x / piv for x in Aug[c]]
        for r in range(n):
            if r != c and Aug[r][c] != 0:
                g = Aug[r][c]
                Aug[r] = [x - g * yy for x, yy in zip(Aug[r], Aug[c])]
    return [row[n:] for row in Aug]


def certificate(rows, start):
    """Earliest columns ≥ start making the k × k minor invertible, and a scaled inverse."""
    k = len(rows)
    cols, basis = [], []          # basis: reduced column vectors with pivot rows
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
    inv = inverse(Pm)
    d = lcm(*[x.denominator for row in inv for x in row])
    Inv = [[int(x * d) for x in row] for row in inv]
    for i in range(k):
        for j in range(k):
            assert sum(Pm[i][t] * Inv[t][j] for t in range(k)) == (d if i == j else 0)
    return cols, Pm, Inv, d


secS, _, secInv, secD = certificate(y, 1)
prodS, prodVal, prodInv, prodD = certificate([q2(a, b) for a, b in PAIRS], 2)

rank = f"""import Paper60.OpusBases.X60.Data

/-! Generated by certificates/opusbases/x60/forms.py. Sample coefficients and integral inverses
for the seven forms `yᵢ` and the eighteen products `y_a y_b` in `pairs` (all quadratic monomials
except the pivots `x₀x₂, x₀x₃, x₀x₄, x₀x₅, x₀x₆, x₁x₃, x₁x₄, x₁x₅, x₂x₄, x₂x₅` of the ten
quadrics). The kernel checks the sample values and both inverses. -/
namespace {NS}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The eighteen quadratic monomials kept (all but the ten pivots). -/
def pairs : Fin 18 → Fin 7 × Fin 7 :=
  ![{", ".join(f"({a}, {b})" for (a, b) in PAIRS)}]

def secSample : Fin 7 → ℕ := {vec(secS)}
def secInv : Fin 7 → Fin 7 → ℤ := {mat(secInv)}

theorem secCheck : ∀ i j, ∑ k, jy i (secSample k) * secInv k j =
    if i = j then {secD} else 0 := by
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
(root / "Paper60/OpusBases/X60/RankData.lean").write_text(rank)
print("ok sec", secS, secD, "prod", prodS, prodD)
print("max |prodInv|", max(abs(x) for row in prodInv for x in row))
