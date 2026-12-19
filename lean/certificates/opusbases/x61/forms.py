"""X₀(61): Brandt theta series, the canonical quadric and cubic, rank certificates, reductions.

Run from lean/ with `python3 -I -B certificates/opusbases/x61/forms.py` (Sage's Python). Writes
Paper60/OpusBases/X61/Data.lean, Paper60/OpusBases/X61/RankData.lean and
Paper60/OpusBases/X61/TensorData.lean. Sage is used only to find the data; every coefficient
is checked in Lean.

S₂(Γ₀(61)) has dimension 4 and no eta quotients. Its forms are differences of quaternary theta
series: the class number of the maximal order of the quaternion algebra ramified at 61 and ∞ is
5, and the lattices I_a·Ī_b/(N(I_a)N(I_b)) (a, b over the right ideal classes; Gram matrix of
2·Nrd, LLL-reduced) give ten distinct theta series θ. We take the first one as θ₀ and, greedily,
four further ones θ₁, …, θ₄ whose differences Dₖ = θₖ − θ₀ span S₂(Γ₀(61)).

The coordinates are x_j = 2f_j, f₀, …, f₃ the echelon basis of S₂(Γ₀(61)) (Sage's
`CuspForms(Gamma0(61), 2).basis()`, f_j = q^(j+1) + O(q⁵); the f_j have half-integral
coefficients). YD_j x_j = Σₖ YC_jk Dₖ. The canonical curve is cut out by
  Q = X₁² − X₀X₂ + X₁X₂ + 2X₂² − X₀X₃ + X₁X₃ − X₂X₃ + X₃²
and the cubic C below (the relation space of degree three modulo X_a·Q, made primitive and
integral). Sturm lengths: 21 in weight 4 and 32 in weight 6 (index 62); the tables run below 32.

RankData: the nine quadratic monomials other than X₀X₂ and the fifteen cubic monomials other than
the five pivots PIV3 are linearly independent on the curve (integral sample inverses).
TensorData: reduction of quadratic forms modulo Q (pivot X₀X₂, coefficient −1) and of cubic
forms modulo X_a·Q and C (pivots PIV3; the 5 × 5 minor is unimodular).
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path

from sage.all import (BrandtModule, CuspForms, Gamma0, QQ, ZZ, QuadraticForm, matrix, vector,
                      PolynomialRing)

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
NS = "Paper60.OpusBases.X61"
p = 61
INDEX = p + 1
S = 6 * INDEX // 12 + 1          # Sturm length in weight 6 (32)
S4 = 4 * INDEX // 12 + 1         # Sturm length in weight 4 (21)
assert (S, S4) == (32, 21)
T = S - 1                        # theta counts through q^T
TSEL = 80                        # precision used to select the theta series
SCALE = 2                        # x_j = 2 f_j

# ---------------------------------------------------------------- Brandt theta series
Bm = BrandtModule(p)
ideals = Bm.right_ideals()
assert len(ideals) == 5


def gram_of(J, scale):
    e = J.basis()
    G = matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / scale)
    G = matrix(ZZ, G)
    U = G.LLL_gram()
    return U.transpose() * G * U


def counts(G, n):
    th = QuadraticForm(ZZ, G).theta_series(n + 1)          # Q(v) = vᵀ G v / 2
    return [int(c) for c in th.padded_list(n + 1)]


pool = {}
for a in ideals:
    for b in ideals:
        G = gram_of(a * b.conjugate(), a.norm() * b.norm())
        assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(4)) and G.det() == p ** 2
        key = tuple(counts(G, TSEL))
        if key not in pool:
            pool[key] = G
keys = list(pool)
assert len(keys) == 10
chosen = [keys[0]]
V = matrix(QQ, 0, TSEL + 1)
for key in keys[1:]:
    row = matrix(QQ, 1, TSEL + 1, [key[n] - keys[0][n] for n in range(TSEL + 1)])
    V2 = V.stack(row)
    if V2.rank() > V.rank():
        V = V2
        chosen.append(key)
    if V.rank() == 4:
        break
assert V.rank() == 4 and len(chosen) == 5


def ldl(G):
    """G = Uᵀ diag(D) U, U upper unitriangular, exact."""
    A = [[QQ(G[i, j]) for j in range(4)] for i in range(4)]
    U = [[QQ(int(i == j)) for j in range(4)] for i in range(4)]
    D = [QQ(0)] * 4
    for i in range(4):
        D[i] = A[i][i] - sum(U[m][i] ** 2 * D[m] for m in range(i))
        assert D[i] > 0
        for j in range(i + 1, 4):
            U[i][j] = (A[i][j] - sum(U[m][i] * U[m][j] * D[m] for m in range(i))) / D[i]
    return U, D


grams = []
for key in chosen:
    G = pool[key]
    H = p * G.inverse()
    assert all(x in ZZ for x in H.list())
    H = matrix(ZZ, H)
    assert all(H[i, i] % 2 == 0 for i in range(4))
    Bv = []
    for i in range(4):
        b = 0
        while not (H[i, i] * 2 * T < p * (b + 1) ** 2):
            b += 1
        Bv.append(b)
    U, D = ldl(G)
    grams.append(dict(G=G, H=H, U=U, D=D, B=Bv, counts=counts(G, T)))
jd = [[grams[k]["counts"][n] - grams[0]["counts"][n] for n in range(S)] for k in range(1, 5)]

# ---------------------------------------------------------------- the echelon basis
PREC = 200
fs = [f.qexp(PREC) for f in CuspForms(Gamma0(p), 2).basis()]
for j in range(4):
    assert fs[j].valuation() == j + 1 and all(fs[j][n] == int(n == j + 1) for n in range(5))
xs = [[QQ(SCALE * f[n]) for n in range(S)] for f in fs]
assert all(c.denominator() == 1 for row in xs for c in row)
xs = [[int(c) for c in row] for row in xs]
Dm = matrix(QQ, [[jd[k][n] for n in range(S)] for k in range(4)])
YC, YD = [], []
for j in range(4):
    c = Dm.solve_left(vector(QQ, xs[j]))
    d = lcm(*[int(QQ(t).denominator()) for t in c])
    YD.append(d)
    YC.append([int(t * d) for t in c])
    assert [sum(YC[j][k] * jd[k][n] for k in range(4)) for n in range(S)] == \
        [d * v for v in xs[j]]
# the same combinations reproduce 2f_j to high precision
th_long = [counts(pool[key], PREC - 1) for key in chosen]
for j in range(4):
    for n in range(PREC):
        v = sum(QQ(YC[j][k]) * (th_long[k + 1][n] - th_long[0][n]) for k in range(4)) / YD[j]
        assert v == SCALE * fs[j][n]


def conv(a, b):
    return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(S)]


jq = {(a, b): conv(xs[a], xs[b]) for a in range(4) for b in range(a, 4)}


def q2(a, b):
    return jq[(min(a, b), max(a, b))]


def cube(a, b, c):
    return conv(q2(a, b), xs[c])


# ---------------------------------------------------------------- the canonical model
R = PolynomialRing(QQ, "x0,x1,x2,x3")
X = R.gens()
Qp = X[1]**2 - X[0]*X[2] + X[1]*X[2] + 2*X[2]**2 - X[0]*X[3] + X[1]*X[3] - X[2]*X[3] + X[3]**2
Cp = (2*X[1]**3 + 6*X[1]**2*X[2] + 5*X[1]*X[2]**2 + 6*X[2]**3 - 2*X[0]**2*X[3]
      - 2*X[0]*X[1]*X[3] - 4*X[1]**2*X[3] + 2*X[1]*X[2]*X[3] - 10*X[2]**2*X[3]
      + 4*X[0]*X[3]**2 - 5*X[1]*X[3]**2 + 6*X[2]*X[3]**2 - 4*X[3]**3)
mons2 = [(a, b) for a in range(4) for b in range(a, 4)]
mons3 = [(a, b, c) for a in range(4) for b in range(a, 4) for c in range(b, 4)]


def mon(t):
    m = R(1)
    for i in t:
        m *= X[i]
    return m


def coeff(f, t):
    return f.monomial_coefficient(mon(t))


QUAD = [(int(coeff(Qp, t)), t) for t in mons2 if coeff(Qp, t) != 0]
CUB = [(int(coeff(Cp, t)), t) for t in mons3 if coeff(Cp, t) != 0]
for n in range(S):
    assert sum(c * q2(*t)[n] for c, t in QUAD) == 0
    assert sum(c * cube(*t)[n] for c, t in CUB) == 0
# Q and C span the relations of degrees two and three modulo X_a·Q (checked on q-expansions)
fl = [[SCALE * f[n] for n in range(PREC)] for f in fs]


def kernel_dim(deg):
    ms = mons2 if deg == 2 else mons3
    rows = []
    for t in ms:
        s = [1] + [0] * (PREC - 1)
        for i in t:
            s = [sum(s[k] * fl[i][n - k] for k in range(n + 1)) for n in range(PREC)]
        rows.append(s)
    return matrix(QQ, rows).left_kernel().dimension()


assert kernel_dim(2) == 1 and kernel_dim(3) == 5
rels = [X[a] * Qp for a in range(4)] + [Cp]
RM = matrix(QQ, [[coeff(f, t) for t in mons3] for f in rels])
assert RM.rank() == 5

# pivots: quadratic X₀X₂ (coefficient −1); cubic: the unimodular 5 × 5 minor with the smallest
# inverse (ties: first in lexicographic order)
assert coeff(Qp, (0, 2)) == -1
best = None
for Sx in combinations(range(20), 5):
    Mx = matrix(ZZ, [[coeff(f, mons3[i]) for f in rels] for i in Sx])
    if abs(Mx.det()) == 1:
        sz = max(abs(c) for c in Mx.inverse().list())
        if best is None or sz < best[0]:
            best = (sz, Sx)
PIV3 = [mons3[i] for i in best[1]]
PAIRS = [t for t in mons2 if t != (0, 2)]
TRIPLES = [t for t in mons3 if t not in PIV3]
assert len(PAIRS) == 9 and len(TRIPLES) == 15

# ---------------------------------------------------------------- Lean helpers


def mat(Mx):
    return "![" + ", ".join("![" + ", ".join(str(v) for v in row) + "]" for row in Mx) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def qs(x):
    f = Fraction(int(QQ(x).numerator()), int(QQ(x).denominator()))
    return str(f.numerator) if f.denominator == 1 else "%d/%d" % (f.numerator, f.denominator)


def qmat(m):
    return "!![" + "; ".join(", ".join(qs(x) for x in r) for r in m) + "]"


def imat(m):
    return "!![" + "; ".join(", ".join(str(x) for x in r) for r in m) + "]"


def arr(name, v):
    return (f"def {name}Data : Array ℤ := #[{', '.join(map(str, v))}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n")


SUB = "₀₁₂₃"
SUP = {2: "²", 3: "³"}


def monstr(t):
    """`x₀²x₂` for the monomial (0, 0, 2)."""
    out = ""
    for i in sorted(set(t)):
        e = t.count(i)
        out += "x" + SUB[i] + SUP.get(e, "")
    return out


def lin_int(terms):
    """Σ c · s for (c, s) as Lean text over ℤ (no leading `+`)."""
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
A("import Paper60.SectionSeven.Brandt.Family\n")
A("/-! Generated by certificates/opusbases/x61/forms.py. Five Brandt-module theta series `θ₀, …, θ₄`")
A("of level 61 (even quaternary lattices of determinant `61²`), with representation counts through")
A(f"`q^{T}` certified by box enumeration; the coordinates `x_j = 2f_j` of the echelon basis")
A("`f_j = q^(j+1) + O(q⁵)` of `S₂(Γ₀(61))` as combinations `YD_j x_j = Σₖ YC_jk (θₖ₊₁ − θ₀)`; the")
A(f"tables of `x_j`, of the products `x_a x_b` and `x_a x_b x_c` below the weight-six Sturm length")
A(f"{S}, and kernel checks of the combinations, of the products, of the quadric `Q` and the cubic `C`. -/\n")
A(f"namespace {NS}\n")
A("open Paper60.SectionSeven.Brandt")
A("open scoped Matrix\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"instance fact_prime_{p} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩\n")
for j, c in enumerate(grams):
    A(f"/-- The Gram matrix of `θ{'₀₁₂₃₄'[j]}`. -/")
    A(f"def th{j} : CountedGram {p} {T} where")
    A(f"  G := {imat(c['G'].rows())}")
    A("  symm := by decide")
    A("  even := by decide")
    A(f"  H := {imat(c['H'].rows())}")
    A("  mul := by decide")
    A("  evenH := by decide")
    A("  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl")
    A(f"  U := {qmat(c['U'])}")
    A(f"  D := ![{', '.join(qs(x) for x in c['D'])}]")
    A("  posD := by intro i; fin_cases i <;> norm_num")
    A("  ldl := by")
    A("    ext i j")
    A("    fin_cases i <;> fin_cases j <;>")
    A("      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num")
    A("  triU := by")
    A("    intro i j h")
    A("    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)")
    A("  diagU := by intro i; fin_cases i <;> rfl")
    A(f"  B := {vec(c['B'])}")
    A(f"  counts := [{', '.join(str(x) for x in c['counts'])}]")
    A("  hB := by decide")
    A("  hcounts := by decide +kernel\n")
A(f"/-- The five lattices. -/")
A(f"def grams : Fin 5 → CountedGram {p} {T} := ![th0, th1, th2, th3, th4]\n")
A("/-- The coefficients of `Dₖ = θₖ₊₁ − θ₀`. -/")
A("def jd (k : Fin 4) : ℕ → ℤ := countDiff (grams k.succ) th0\n")
A("/-- Cauchy product of coefficient tables. -/")
A("def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2\n")
for j in range(4):
    A(arr(f"jy{j}", xs[j]))
A("def jy : Fin 4 → ℕ → ℤ := ![jy0, jy1, jy2, jy3]\n")
A(f"/-- `YD_j x_j = Σₖ YC_jk Dₖ`. -/")
A(f"def YC : Fin 4 → Fin 4 → ℤ := {mat(YC)}\n")
A(f"def YD : Fin 4 → ℤ := {vec(YD)}\n")
A(f"theorem y_check : ∀ (j : Fin 4) (n : Fin {S}), ∑ k, YC j k * jd k n = YD j * jy j n := by")
A("  decide +kernel\n")
A("/-- `x_j = 2q^(j+1) + O(q⁵)`. -/")
A("theorem echelon_check : ∀ (j : Fin 4) (n : Fin 5), jy j n = if (n : ℕ) = j + 1 then 2 else 0 := by")
A("  decide +kernel\n")
for (a, b) in jq:
    A(arr(f"jq{a}{b}", jq[(a, b)]))
A("/-- The products `x_a x_b`, as a symmetric matrix of tables. -/")
A("def jq : Fin 4 → Fin 4 → ℕ → ℤ :=")
A("  ![" + ", ".join("![" + ", ".join("jq%d%d" % (min(a, b), max(a, b)) for b in range(4)) + "]"
                     for a in range(4)) + "]\n")
A(f"theorem jq_check : ∀ (a b : Fin 4) (n : Fin {S}), conv (jy a) (jy b) n = jq a b n := by")
A("  decide +kernel\n")
A("/-- Coefficient `n` of `x_a x_b x_c`. -/")
A("def cubeJet (a b c : Fin 4) (n : ℕ) : ℤ := conv (jq a b) (jy c) n\n")
A(f"theorem quad_check : ∀ n : Fin {S}, "
  + lin_int([(c, "jq %d %d n" % t) for c, t in QUAD]) + " = 0 := by")
A("  decide +kernel\n")
A(f"theorem cubic_check : ∀ n : Fin {S},")
A("    " + lin_int([(c, "cubeJet %d %d %d n" % t) for c, t in CUB]) + " = 0 := by")
A("  decide +kernel\n")
A(f"end {NS}")
(root / "Paper60/OpusBases/X61").mkdir(parents=True, exist_ok=True)
(root / "Paper60/OpusBases/X61/Data.lean").write_text("\n".join(L) + "\n")


# ---------------------------------------------------------------- RankData.lean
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
A("/-! Generated by certificates/opusbases/x61/forms.py. Sample coefficients and integral inverses")
A("for the four forms `x_j`, the nine products `x_a x_b` in `pairs` (all monomials but `x₀x₂`) and")
A("the fifteen products `x_a x_b x_c` in `triples` (all cubic monomials but the five pivots")
A(", ".join("`%s`" % monstr(t) for t in PIV3) + ", which carry a unimodular minor of the relations")
A("`X_a·Q` and `C`). The kernel checks the sample values and the three inverses. -/")
A(f"namespace {NS}\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A("/-- The nine quadratic monomials kept (all but `X₀X₂`). -/")
A("def pairs : Fin 9 → Fin 4 × Fin 4 :=")
A("  ![" + ", ".join("(%d, %d)" % t for t in PAIRS) + "]\n")
A("/-- The fifteen cubic monomials kept. -/")
A("def triples : Fin 15 → Fin 4 × Fin 4 × Fin 4 :=")
A("  ![" + ", ".join("(%d, %d, %d)" % t for t in TRIPLES) + "]\n")
A(f"def secSample : Fin 4 → ℕ := {vec(secS)}")
A(f"def secInv : Fin 4 → Fin 4 → ℤ := {mat(secInv)}\n")
A("theorem secCheck : ∀ i j, ∑ k, jy i (secSample k) * secInv k j =")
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
(root / "Paper60/OpusBases/X61/RankData.lean").write_text("\n".join(L) + "\n")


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


qrho = []
for t in PAIRS:
    c = coeff(Qp, t)
    e = tsum(t)
    if c != 0:
        e += (" - " if c > 0 else " + ") + ("" if abs(c) == 1 else "%s * " % abs(c)) + "qlam q"
    qrho.append(e)
Mp = matrix(ZZ, [[coeff(f, t) for f in rels] for t in PIV3])
assert abs(Mp.det()) == 1
Minv = Mp.inverse()
assert all(c in ZZ for c in Minv.list())
mult_names = ["cl0 q", "cl1 q", "cl2 q", "cl3 q", "clam q"]
mult_defs = []
for i in range(5):
    parts = [(Minv[i, j], "(" + tsum(t) + ")") for j, t in enumerate(PIV3) if Minv[i, j] != 0]
    mult_defs.append(lin([c for c, _ in parts], [n for _, n in parts]))
crho = []
for t in TRIPLES:
    cs = [-coeff(f, t) for f in rels]
    e = tsum(t)
    rest = lin(cs, mult_names)
    if rest != "0":
        e += " - " + rest[1:] if rest.startswith("-") else " + " + rest
    crho.append(e)
# sanity check of the decomposition with symbolic coefficients
names = ["q%d%d%d" % t for t in product(range(4), repeat=3)]
Rq = PolynomialRing(QQ, names + ["y0", "y1", "y2", "y3"])
qv = dict(zip(product(range(4), repeat=3), Rq.gens()[:64]))
xx = Rq.gens()[64:]
form = sum(qv[t] * xx[t[0]] * xx[t[1]] * xx[t[2]] for t in qv)
Tp = vector(Rq, [sum(qv[s] for s in sym(t)) for t in PIV3])
mult = Minv.change_ring(Rq) * Tp
rem = form - sum(mult[a] * xx[a] for a in range(4)) * Qp(*xx) - mult[4] * Cp(*xx)
tot = sum((sum(qv[s] for s in sym(t)) - sum(mult[i] * Rq(coeff(f, t)) for i, f in enumerate(rels)))
          * xx[t[0]] * xx[t[1]] * xx[t[2]] for t in TRIPLES)
assert rem == tot

L = []
A = L.append
A(f"import {NS}.SplitData")
A(f"import {NS}.RankData")
A("")
A("/-! Generated by certificates/opusbases/x61/forms.py. Reduction of a quadratic form modulo the")
A("canonical quadric `Q` (pivot `x₀x₂`) and of a cubic form modulo `x_a·Q` and `C` (pivots")
A(", ".join("`%s`" % monstr(t) for t in PIV3) + "): the multipliers and the remainders on the")
A("monomials of `pairs` and `triples`. -/")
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
A("def qlam (q : Fin 4 × Fin 4 → B) : B := -(%s)" % tsum((0, 2)))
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
A("theorem cub_decomp (q : Fin 4 × Fin 4 × Fin 4 → B) (x : Fin 4 → B) :")
A("    ∑ p : Fin 4 × Fin 4 × Fin 4, q p * (x p.1 * x p.2.1 * x p.2.2) =")
A("      (cl0 q * x 0 + cl1 q * x 1 + cl2 q * x 2 + cl3 q * x 3) * Qf (x 0) (x 1) (x 2) (x 3) +")
A("        clam q * Cf (x 0) (x 1) (x 2) (x 3) +")
A("      ∑ a : Fin 15, crho q a * (x (triples a).1 * x (triples a).2.1 * x (triples a).2.2) := by")
A("  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]")
A("  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, crho, triples, Matrix.cons_val_succ,")
A("    Matrix.cons_val_zero, cl0, cl1, cl2, cl3, clam, Qf, Cf]")
A("  ring")
A("")
A(f"end {NS}")
A("")
(root / "Paper60/OpusBases/X61/TensorData.lean").write_text("\n".join(L))

print("thetas:", [list(k[:12]) for k in chosen])
print("boxes:", [[2 * b + 1 for b in g["B"]] for g in grams])
print("YC =", YC, " YD =", YD)
print("QUAD =", QUAD)
print("CUB =", CUB)
print("PIV3 =", PIV3, " max|Minv| =", best[0])
print("secD, prodD, cubD =", secD, prodD, cubD, " samples:", secS, prodS, cubS)
print("max |cubInv| =", max(abs(x) for row in cubInv for x in row))
