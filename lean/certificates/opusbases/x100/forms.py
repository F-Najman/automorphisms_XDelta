"""X₀(100): seven weight-two eta quotients in toric coordinates and the ten quadrics.

Run from lean/ with `python3 -I -B certificates/opusbases/x100/forms.py`. Writes
Paper60/OpusBases/X100/Data.lean (Euler certificates for the seven eta quotients, the 28 products
z_a z_b, and kernel checks of the ten quadrics below the weight-four Sturm length 61) and
Paper60/OpusBases/X100/RankData.lean (sample coefficients and integral inverses for the seven forms
and the eighteen non-pivot products in `pairs`).

The seven eta quotients (exponents at 1, 2, 4, 5, 10, 20, 25, 50, 100) are the toric coordinates
of the sextic del Pezzo surface through the canonical model (see `explore.sage`):

  z₀ = η₂η₁₀²η₅₀                                    weight (0, 0)  (centre)
  z₁ = η₄η₁₀²η₅₀²/η₁₀₀                             weight (1, 0)
  z₂ = η₂²η₁₀²η₂₅/η₁                                weight (1, 1)
  z₃ = η₂³η₁₀²η₂₅η₁₀₀/(η₁η₄η₅₀)                    weight (0, 1)
  z₄ = η₂²η₁₀²η₁₀₀/η₄                               weight (−1, 0)
  z₅ = η₁η₁₀²η₅₀²/η₂₅                              weight (−1, −1)
  z₆ = η₁η₄η₁₀²η₅₀³/(η₂η₂₅η₁₀₀)                    weight (0, −1)

The exponent vector of zᵢ is that of z₀ plus wt(i)₁·u + wt(i)₂·v, u = η₄η₅₀/(η₂η₁₀₀),
v = η₂²η₂₅η₁₀₀/(η₁η₄η₅₀²) (as exponent vectors), so the nine binomials z_a z_b = z_c z_d (a + b = c + d in
weights) are identities of eta products. The tenth quadric (the curve on the surface) is
  C = 2z₀² − 2z₀z₁ − 2z₀z₂ + 2z₀z₃ − 2z₀z₄ − 2z₀z₅ + 2z₀z₆ + z₁z₂ − z₂z₃ − z₃z₄ + z₄z₅ − z₅z₆ − z₁z₆.
All seven are cusp forms on Γ₀(100) with trivial character (Ligozat).
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import sys

root = Path.cwd()
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step  # noqa: E402

NS = "Paper60.OpusBases.X100"
N = 100
DIVS = [1, 2, 4, 5, 10, 20, 25, 50, 100]
ETA = [[0, 1, 0, 0, 2, 0, 0, 1, 0],       # z₀ = η₂η₁₀²η₅₀
       [0, 0, 1, 0, 2, 0, 0, 2, -1],      # z₁ = η₄η₁₀²η₅₀²/η₁₀₀
       [-1, 2, 0, 0, 2, 0, 1, 0, 0],      # z₂ = η₂²η₁₀²η₂₅/η₁
       [-1, 3, -1, 0, 2, 0, 1, -1, 1],    # z₃ = η₂³η₁₀²η₂₅η₁₀₀/(η₁η₄η₅₀)
       [0, 2, -1, 0, 2, 0, 0, 0, 1],      # z₄ = η₂²η₁₀²η₁₀₀/η₄
       [1, 0, 0, 0, 2, 0, -1, 2, 0],      # z₅ = η₁η₁₀²η₅₀²/η₂₅
       [1, -1, 1, 0, 2, 0, -1, 3, -1]]    # z₆ = η₁η₄η₁₀²η₅₀³/(η₂η₂₅η₁₀₀)
NE = len(ETA)
WT = [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
U = [0, -1, 1, 0, 0, 0, 0, 1, -1]
V = [-1, 2, -1, 0, 0, 0, 1, -2, 1]
for e, (a, b) in zip(ETA, WT):
    assert e == [x + a * u + b * v for x, u, v in zip(ETA[0], U, V)]
INDEX = 180                     # [SL₂(ℤ) : Γ₀(100)] = 100 · (3/2) · (6/5)
S = 4 * INDEX // 12 + 1         # Sturm length in weight 4 (61)
P = S                           # eta jets are certified for n ≤ P
assert S == 61

# The ten quadrics as (c, (a, b)), a ≤ b: nine binomials, then the curve C.
QUADS = [
    [(1, (1, 4)), (-1, (0, 0))],
    [(1, (2, 5)), (-1, (0, 0))],
    [(1, (3, 6)), (-1, (0, 0))],
    [(1, (1, 3)), (-1, (0, 2))],
    [(1, (2, 4)), (-1, (0, 3))],
    [(1, (3, 5)), (-1, (0, 4))],
    [(1, (4, 6)), (-1, (0, 5))],
    [(1, (1, 5)), (-1, (0, 6))],
    [(1, (2, 6)), (-1, (0, 1))],
    [(1, (1, 2)), (2, (0, 0)), (-2, (0, 1)), (-2, (0, 2)), (2, (0, 3)), (-2, (0, 4)), (-2, (0, 5)),
     (2, (0, 6)), (-1, (2, 3)), (-1, (3, 4)), (1, (4, 5)), (-1, (5, 6)), (-1, (1, 6))],
]
PIVOTS = [(1, 4), (2, 5), (3, 6), (1, 3), (2, 4), (3, 5), (4, 6), (1, 5), (2, 6), (1, 2)]
MONS = [(a, b) for a in range(7) for b in range(a, 7)]
PAIRS = [m for m in MONS if m not in PIVOTS]
assert len(PAIRS) == 18
for k, q in enumerate(QUADS):
    assert all(a <= b for _, (a, b) in q) and len({m for _, m in q}) == len(q)
    assert (1, PIVOTS[k]) in q
    assert all(PIVOTS[k] not in [m for _, m in q2] for j, q2 in enumerate(QUADS) if j != k)
# the binomials are weight-homogeneous
for q in QUADS[:9]:
    ws = {(WT[a][0] + WT[b][0], WT[a][1] + WT[b][1]) for _, (a, b) in q}
    assert len(ws) == 1


def cusp_orders(e):
    """Orders at the cusps 1/c, c ∣ 100, in the local parameter (Ligozat)."""
    return [Fraction(N, 24) * sum(Fraction(gcd(c, d) ** 2 * a, gcd(c, N // c) * c * d)
                                  for d, a in zip(DIVS, e)) for c in DIVS]


def lean_order(e, c):
    """`etaQuotientOrder 100 e c` of Tau Ceti: Σ_δ gcd(δ, c)² r_δ / (24 δ)."""
    return sum(Fraction(gcd(d, c) ** 2 * a, 24 * d) for d, a in zip(DIVS, e))


for e in ETA:
    assert sum(e) == 4
    assert sum(d * a for d, a in zip(DIVS, e)) % 24 == 0
    assert sum((N // d) * a for d, a in zip(DIVS, e)) % 24 == 0
    assert all(v > 0 for v in cusp_orders(e))
    assert all(lean_order(e, c) > 0 for c in DIVS)
    sq = Fraction(1)
    for d, a in zip(DIVS, e):
        sq *= Fraction(d) ** a
    assert sq.denominator == 1 and round(sq.numerator ** 0.5) ** 2 == sq.numerator   # trivial character
orders = [sum(d * a for d, a in zip(DIVS, e)) // 24 for e in ETA]
assert orders == [3, 1, 2, 4, 5, 4, 2]


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def mat(Mx):
    return "![" + ", ".join(vec(row) for row in Mx) + "]"


def conv(x, z):
    return [sum(x[k] * z[n - k] for k in range(n + 1)) for n in range(S)]


# ---- eta jets (Euler certificates through q^P)
jets = []
data = f"""import Paper60.SectionSeven.ResidualPackedEta

/-! Generated by certificates/opusbases/x100/forms.py. The seven eta quotients `z₀ = η₂η₁₀²η₅₀`,
`z₁ = η₄η₁₀²η₅₀²/η₁₀₀`, `z₂ = η₂²η₁₀²η₂₅/η₁`, `z₃ = η₂³η₁₀²η₂₅η₁₀₀/(η₁η₄η₅₀)`,
`z₄ = η₂²η₁₀²η₁₀₀/η₄`, `z₅ = η₁η₁₀²η₅₀²/η₂₅`, `z₆ = η₁η₄η₁₀²η₅₀³/(η₂η₂₅η₁₀₀)` on Γ₀(100) with
their q-expansions through `q^{P}` (Euler certificates); the 28 products `z_a z_b`; and the ten
quadrics `Q₀, …, Q₉` (nine binomials and the curve `C`) on the tables below the weight-four Sturm
length {S}. -/

namespace {NS}
open Paper60.SectionSeven.Residual
open PowerSeries

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exponents of `z₀, …, z₆` at the divisors of 100. -/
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

y = jets
# Independent check of the jets: direct product expansion.
for e, row, o in zip(ETA, jets, orders):
    q = [0] * (S + 40)
    q[o] = 1
    for d, a in zip(DIVS, e):
        for m in range(1, S + 40):
            for _ in range(abs(a)):
                if d * m >= S + 40:
                    continue
                if a > 0:
                    for n in range(S + 39, d * m - 1, -1):
                        q[n] -= q[n - d * m]
                else:
                    for n in range(d * m, S + 40):
                        q[n] += q[n - d * m]
    assert q[:S] == row
# Leading coefficients: z₀ = q³ − …, and the first nonzero coefficient of every form is 1.
for row, o in zip(jets, orders):
    assert all(c == 0 for c in row[:o]) and row[o] == 1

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


data += """/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

"""
for (a, b), v in jq.items():
    data += arr(f"jq{a}{b}", v)
jqm = [[f"jq{min(a, b)}{max(a, b)}" for b in range(7)] for a in range(7)]
data += f"""/-- The products `z_a z_b`, as a symmetric matrix of tables. -/
def jq : Fin 7 → Fin 7 → ℕ → ℤ :=
  {mat(jqm)}

theorem jq_check : ∀ (a b : Fin 7) (n : Fin {S}), conv (etaJet a) (etaJet b) n = jq a b n := by
  decide +kernel

"""
for k, q in enumerate(QUADS):
    data += f"""theorem quad_check{k} : ∀ n : Fin {S}, {lin(term(c, f"jq {a} {b} n") for c, (a, b) in q)} = 0 := by
  decide +kernel

"""
data += f"end {NS}\n"
(root / "Paper60/OpusBases/X100/Data.lean").write_text(data)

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
    inv = inverse(Pm)
    d = lcm(*[x.denominator for row in inv for x in row])
    Inv = [[int(x * d) for x in row] for row in inv]
    for i in range(k):
        for j in range(k):
            assert sum(Pm[i][t] * Inv[t][j] for t in range(k)) == (d if i == j else 0)
    return cols, Pm, Inv, d


secS, secVal, secInv, secD = certificate(y, 1)
prodS, prodVal, prodInv, prodD = certificate([q2(a, b) for a, b in PAIRS], 2)

rank = f"""import Paper60.OpusBases.X100.Data

/-! Generated by certificates/opusbases/x100/forms.py. Sample coefficients and integral inverses
for the seven forms `zᵢ` and the eighteen products `z_a z_b` in `pairs` (all quadratic monomials
except the pivots `z₁z₄, z₂z₅, z₃z₆, z₁z₃, z₂z₄, z₃z₅, z₄z₆, z₁z₅, z₂z₆, z₁z₂` of the ten
quadrics). The kernel checks the sample values and both inverses. -/
namespace {NS}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The eighteen quadratic monomials kept (all but the ten pivots). -/
def pairs : Fin 18 → Fin 7 × Fin 7 :=
  ![{", ".join(f"({a}, {b})" for (a, b) in PAIRS)}]

def secSample : Fin 7 → ℕ := {vec(secS)}
def secVal : Fin 7 → Fin 7 → ℤ := {mat(secVal)}
def secInv : Fin 7 → Fin 7 → ℤ := {mat(secInv)}

theorem secVal_check : ∀ i k, etaJet i (secSample k) = secVal i k := by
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
(root / "Paper60/OpusBases/X100/RankData.lean").write_text(rank)
print("ok sec", secS, secD, "prod", prodS, prodD)
print("max |prodInv|", max(abs(x) for row in prodInv for x in row))
