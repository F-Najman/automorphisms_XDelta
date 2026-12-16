"""X₀(38): two weight-two eta quotients, two Hecke translates, the canonical quadric and cubic.

Run from lean/ with `python3 -I -B certificates/opusbases/x38/forms.py`. Writes
Paper60/OpusBases/X38/Data.lean (Hecke-translate tables, the coordinate tables of the echelon basis
f₀, …, f₃ of S₂(Γ₀(38)), the products y_a y_b, kernel checks of the products and of the quadric Q
and the cubic C below the weight-six Sturm length 31) and Paper60/OpusBases/X38/RankData.lean
(sample coefficients and integral inverses for the four forms, nine quadratic and fifteen cubic
monomials).

Only two weight-two cusp eta quotients exist on Γ₀(38):
  EA = η₂³η₁₉³/(η₁η₃₈) = f₀ + f₁ − f₂,   EB = η₁³η₃₈³/(η₂η₁₉) = f₃
(Hecke570.Source38, whose jets through q¹¹⁶ this script recomputes and compares). Every T_p with
p ∤ 38 preserves the 3-dimensional W₃₈-eigenspace {x₁ = −x₂} (in the f-coordinates) that contains
EA and EB: the old components of EA and EB are proportional. So good-prime Hecke translates never
reach f₁, f₂ separately. U₂ (`heckeGamma0 38 2`, coefficient formula a_n(U₂ f) = a_{2n}(f)) breaks
the symmetry: U₂ EB = f₁ + f₂ + 2f₃. The base forms are
  b₀ = EA, b₁ = EB, b₂ = T₃ EA, b₃ = U₂ EB,
and YD_j f_j = Σ_i YC_ji b_i with the matrices printed below.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path
import re

root = Path.cwd()
NS = "Paper60.OpusBases.X38"
N = 38
INDEX = 60                      # [SL₂(ℤ) : Γ₀(38)] = 38 · (3/2) · (20/19)
S = 6 * INDEX // 12 + 1         # Sturm length in weight 6 (31)
S4 = 4 * INDEX // 12 + 1        # Sturm length in weight 4 (21)
JET = 117                       # length of Hecke570's jets
assert (S, S4) == (31, 21)

# ---- eta jets
RA = {1: -1, 2: 3, 19: 3, 38: -1}
RB = {1: 3, 2: -1, 19: -1, 38: 3}


def eta_jet(r, L):
    """q^{Σ d r_d / 24} ∏_d ∏_n (1 − q^{dn})^{r_d}, coefficients 0..L−1."""
    s = sum(d * e for d, e in r.items())
    assert s % 24 == 0
    f = [0] * L
    f[s // 24] = 1
    for d, e in r.items():
        for _ in range(abs(e)):
            for m in range(d, L, d):
                if e > 0:   # multiply by 1 − q^m
                    for n in range(L - 1, m - 1, -1):
                        f[n] -= f[n - m]
                else:       # divide by 1 − q^m
                    for n in range(m, L):
                        f[n] += f[n - m]
    return f


A = eta_jet(RA, JET)
B = eta_jet(RB, JET)

src = (root / "Paper60/CharacterHeckeWork/Hecke570/Source38.lean").read_text()


def lean_list(name):
    body = re.search(rf"def {name} : Jet := \[(.*?)\]", src, re.S).group(1)
    return [int(x) for x in body.replace("\n", " ").split(",")]


assert lean_list("jetA") == A and lean_list("jetB") == B

# ---- Hecke translates
t3 = [A[3 * n] + (3 * A[n // 3] if n % 3 == 0 else 0) for n in range(S)]
u2 = [B[2 * n] for n in range(S)]
assert 3 * (S - 1) < JET
jb = [A[:S], B[:S], t3, u2]

# ---- echelon basis f_j = q^{j+1} + O(q^5): invert the 4 × 4 block at q¹..q⁴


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


M = [[jb[i][n] for n in range(1, 5)] for i in range(4)]     # M[i][n-1] = a_n(b_i)
Minv = inverse(M)                                             # f_j = Σ_i Minv[j][i] b_i
YD = [lcm(*[x.denominator for x in Minv[j]]) for j in range(4)]
YC = [[int(Minv[j][i] * YD[j]) for i in range(4)] for j in range(4)]
assert YC == [[2, -1, 1, 0], [-1, -1, -1, 1], [1, -3, 1, 1], [0, 1, 0, 0]], YC
assert YD == [1, 2, 2, 1], YD
y = []
for j in range(4):
    row = [sum(YC[j][i] * jb[i][n] for i in range(4)) for n in range(S)]
    assert all(v % YD[j] == 0 for v in row)
    y.append([v // YD[j] for v in row])
# Sage: CuspForms(Gamma0(38), 2).basis(), first twelve coefficients.
SAGE = [[0, 1, 0, 0, 0, 1, -2, -1, -2, -1, 2, -3],
        [0, 0, 1, 0, 0, 0, -2, 0, -2, 0, 3, 0],
        [0, 0, 0, 1, 0, 2, -2, -2, -3, 0, 5, -4],
        [0, 0, 0, 0, 1, -3, 1, 2, 2, -1, -4, 1]]
assert [r[:12] for r in y] == SAGE
assert [A[n] for n in range(S)] == [y[0][n] + y[1][n] - y[2][n] for n in range(S)]
assert [B[n] for n in range(S)] == y[3]


def conv(x, z):
    return [sum(x[k] * z[n - k] for k in range(n + 1)) for n in range(S)]


jq = {(a, b): conv(y[a], y[b]) for a in range(4) for b in range(a, 4)}


def q2(a, b):
    return jq[(min(a, b), max(a, b))]


def cube(a, b, c):
    return conv(q2(a, b), y[c])


# Q = X1² − X0X2 + X2² + X1X3 + X2X3 + X3²
QUAD = [(1, (1, 1)), (-1, (0, 2)), (1, (2, 2)), (1, (1, 3)), (1, (2, 3)), (1, (3, 3))]
# C = X1³ − 3X0X2² + 3X1X2² + 2X2³ − X0²X3 − 2X0X2X3 + 7X1X2X3 + 3X2²X3 − X0X3² + 4X1X3²
#     + 3X2X3² + X3³
CUB = [(1, (1, 1, 1)), (-3, (0, 2, 2)), (3, (1, 2, 2)), (2, (2, 2, 2)), (-1, (0, 0, 3)),
       (-2, (0, 2, 3)), (7, (1, 2, 3)), (3, (2, 2, 3)), (-1, (0, 3, 3)), (4, (1, 3, 3)),
       (3, (2, 3, 3)), (1, (3, 3, 3))]
assert all(sum(c * q2(*m)[n] for c, m in QUAD) == 0 for n in range(S))
assert all(sum(c * cube(*m)[n] for c, m in CUB) == 0 for n in range(S))

PAIRS = [(a, b) for a in range(4) for b in range(a, 4) if (a, b) != (0, 2)]
DROP3 = [(0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 2, 2), (0, 2, 3)]
TRIPLES = [(a, b, c) for a in range(4) for b in range(a, 4) for c in range(b, 4)
           if (a, b, c) not in DROP3]
assert len(PAIRS) == 9 and len(TRIPLES) == 15

# The five dropped cubic monomials carry an invertible minor of the relations X_a·Q and C, so the
# fifteen kept monomials are independent modulo the degree-three part of the canonical ideal.
mons3 = [(a, b, c) for a in range(4) for b in range(a, 4) for c in range(b, 4)]
rels = []
for a in range(4):
    v = {m: 0 for m in mons3}
    for c, (i, j) in QUAD:
        v[tuple(sorted((a, i, j)))] += c
    rels.append(v)
rels.append({m: 0 for m in mons3} | {m: c for c, m in CUB})
assert inverse([[r[m] for m in DROP3] for r in rels]) is not None

# ---- Data.lean


def arr(name, v):
    return (f"def {name}Data : Array ℤ := #[{', '.join(map(str, v))}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n\n")


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def mat(Mx):
    return "![" + ", ".join(vec(row) for row in Mx) + "]"


def term(c, s):
    if c == 1:
        return f" + {s}"
    if c == -1:
        return f" - {s}"
    return f" + {c} * {s}" if c > 0 else f" - {-c} * {s}"


def lin(terms):
    s = "".join(terms)
    return s[3:] if s.startswith(" + ") else "-" + s[3:]


quad_lhs = lin(term(c, f"jq {a} {b} n") for c, (a, b) in QUAD)
cub_lhs = lin(term(c, f"cubeJet {a} {b} {d} n") for c, (a, b, d) in CUB)

data = f"""import Paper60.CharacterHeckeWork.Hecke570.Source38

/-! Generated by certificates/opusbases/x38/forms.py. The two weight-two eta quotients on Γ₀(38),
`EA = η₂³η₁₉³/(η₁η₃₈)` and `EB = η₁³η₃₈³/(η₂η₁₉)`, with Hecke570's certified jets through `q¹¹⁶`;
the tables of `T₃ EA` and `U₂ EB` below the weight-six Sturm length {S}; the coordinate tables of
the echelon basis `f₀, …, f₃` of `S₂(Γ₀(38))` (`f_j = q^(j+1) + O(q⁵)`), with
`YD j · f_j = Σᵢ YC j i · bᵢ` for `b = (EA, EB, T₃ EA, U₂ EB)`; the ten products `f_a f_b`; and the
relations `Q = X₁² − X₀X₂ + X₂² + X₁X₃ + X₂X₃ + X₃²` and
`C = X₁³ − 3X₀X₂² + 3X₁X₂² + 2X₂³ − X₀²X₃ − 2X₀X₂X₃ + 7X₁X₂X₃ + 3X₂²X₃ − X₀X₃² + 4X₁X₃² + 3X₂X₃² + X₃³`
on the tables. -/

namespace {NS}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Coefficient `n` of `EA` (Hecke570's jet, valid for `n < {JET}`). -/
def jA (n : ℕ) : ℤ := Paper60.CharacterHeckeWork.Hecke570.jetA.getD n 0

/-- Coefficient `n` of `EB` (Hecke570's jet, valid for `n < {JET}`). -/
def jB (n : ℕ) : ℤ := Paper60.CharacterHeckeWork.Hecke570.jetB.getD n 0

"""
data += arr("jt3", t3) + arr("ju2", u2)
data += f"""/-- `aₙ(T₃ EA) = a₃ₙ(EA) + [3 ∣ n] 3 a_(n/3)(EA)`. -/
theorem t3_check : ∀ n : Fin {S},
    jA (3 * n) + (if 3 ∣ (n : ℕ) then 3 * jA ((n : ℕ) / 3) else 0) = jt3 n := by
  decide +kernel

/-- `aₙ(U₂ EB) = a₂ₙ(EB)`. -/
theorem u2_check : ∀ n : Fin {S}, jB (2 * n) = ju2 n := by
  decide +kernel

/-- Coefficients of the base forms `EA, EB, T₃ EA, U₂ EB`. -/
def jb : Fin 4 → ℕ → ℤ := ![jA, jB, jt3, ju2]

/-- `YD j · f_j = Σᵢ YC j i · bᵢ`. -/
def YC : Fin 4 → Fin 4 → ℤ := {mat(YC)}

def YD : Fin 4 → ℤ := {vec(YD)}

"""
for j in range(4):
    data += arr(f"jy{j}", y[j])
data += f"""def jy : Fin 4 → ℕ → ℤ := ![jy0, jy1, jy2, jy3]

theorem y_check : ∀ (j : Fin 4) (n : Fin {S}), ∑ i, YC j i * jb i n = YD j * jy j n := by
  decide +kernel

/-- `f_j = q^(j+1) + O(q⁵)`. -/
theorem echelon_check : ∀ (j : Fin 4) (n : Fin 5), jy j n = if (n : ℕ) = j + 1 then 1 else 0 := by
  decide +kernel

/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

"""
for (a, b), v in jq.items():
    data += arr(f"jq{a}{b}", v)
jqm = [[f"jq{min(a, b)}{max(a, b)}" for b in range(4)] for a in range(4)]
data += f"""/-- The products `f_a f_b`, as a symmetric matrix of tables. -/
def jq : Fin 4 → Fin 4 → ℕ → ℤ :=
  {mat(jqm)}

theorem jq_check : ∀ (a b : Fin 4) (n : Fin {S}), conv (jy a) (jy b) n = jq a b n := by
  decide +kernel

/-- Coefficient `n` of `f_a f_b f_c`. -/
def cubeJet (a b c : Fin 4) (n : ℕ) : ℤ := conv (jq a b) (jy c) n

theorem quad_check : ∀ n : Fin {S}, {quad_lhs} = 0 := by
  decide +kernel

theorem cubic_check : ∀ n : Fin {S},
    {cub_lhs} = 0 := by
  decide +kernel

end {NS}
"""
(root / "Paper60/OpusBases/X38/Data.lean").write_text(data)

# ---- rank certificates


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
cubS, cubVal, cubInv, cubD = certificate([cube(*t) for t in TRIPLES], 3)

rank = f"""import Paper60.OpusBases.X38.Data

/-! Generated by certificates/opusbases/x38/forms.py. Sample coefficients and integral inverses
for the four forms `f_j`, the nine products `f_a f_b` in `pairs` (all monomials but `f₀f₂`) and
the fifteen products `f_a f_b f_c` in `triples` (all cubic monomials but `f₀²f₂`, `f₀²f₃`,
`f₀f₁f₂`, `f₀f₂²`, `f₀f₂f₃`, which carry an invertible minor of the relations `X_a·Q` and `C`).
The kernel checks the sample values and the three inverses. -/
namespace {NS}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The nine quadratic monomials kept (all but `X₀X₂`). -/
def pairs : Fin 9 → Fin 4 × Fin 4 :=
  ![{", ".join(f"({a}, {b})" for (a, b) in PAIRS)}]

/-- The fifteen cubic monomials kept. -/
def triples : Fin 15 → Fin 4 × Fin 4 × Fin 4 :=
  ![{", ".join(f"({a}, {b}, {c})" for (a, b, c) in TRIPLES)}]

def secSample : Fin 4 → ℕ := {vec(secS)}
def secInv : Fin 4 → Fin 4 → ℤ := {mat(secInv)}

theorem secCheck : ∀ i j, ∑ k, jy i (secSample k) * secInv k j =
    if i = j then {secD} else 0 := by
  decide +kernel

def prodSample : Fin 9 → ℕ := {vec(prodS)}
def prodVal : Fin 9 → Fin 9 → ℤ := {mat(prodVal)}
def prodInv : Fin 9 → Fin 9 → ℤ := {mat(prodInv)}

theorem prodVal_check : ∀ i k, jq (pairs i).1 (pairs i).2 (prodSample k) = prodVal i k := by
  decide +kernel

theorem prodCheck : ∀ i j, ∑ k, prodVal i k * prodInv k j = if i = j then {prodD} else 0 := by
  decide +kernel

def cubSample : Fin 15 → ℕ := {vec(cubS)}
def cubVal : Fin 15 → Fin 15 → ℤ :=
  {mat(cubVal)}
def cubInv : Fin 15 → Fin 15 → ℤ :=
  {mat(cubInv)}

theorem cubVal_check : ∀ i k,
    cubeJet (triples i).1 (triples i).2.1 (triples i).2.2 (cubSample k) = cubVal i k := by
  decide +kernel

theorem cubCheck : ∀ i j, ∑ k, cubVal i k * cubInv k j = if i = j then {cubD} else 0 := by
  decide +kernel

theorem secSample_lt : ∀ k, secSample k < {S} := by decide
theorem prodSample_lt : ∀ k, prodSample k < {S} := by decide
theorem cubSample_lt : ∀ k, cubSample k < {S} := by decide

end {NS}
"""
(root / "Paper60/OpusBases/X38/RankData.lean").write_text(rank)
print("ok YC", YC, "YD", YD)
print("sec", secS, secD, "prod", prodS, prodD, "cub", cubS, cubD)
print("max |cubInv|", max(abs(x) for row in cubInv for x in row))
