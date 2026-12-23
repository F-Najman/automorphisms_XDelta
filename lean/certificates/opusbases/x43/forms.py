"""X₀(43): Brandt theta series, the canonical plane quartic, rank certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/x43/forms.py` (Sage's Python). Writes
Paper60/OpusBases/X43/Data.lean and Paper60/OpusBases/X43/RankData.lean. Sage is used only to find
the data; every coefficient is checked in Lean.

S₂(Γ₀(43)) has dimension 3. Its forms are differences of quaternary theta series: the class
number of the maximal order of the quaternion algebra ramified at 43 and ∞ is 4, and the lattices
I_a·Ī_b/(N(I_a)N(I_b)) (a, b over the right ideal classes; Gram matrix of 2·Nrd, LLL-reduced)
give seven distinct theta series θ. We take the first one as θ₀ and, greedily, three further ones
θ₁, θ₂, θ₃ whose differences Dₖ = θₖ − θ₀ span S₂(Γ₀(43)).

The coordinates are, in terms of Sage's echelon basis f₀ = q + …, f₁ = q² + …, f₂ = q³ + … of
S₂(Γ₀(43)) (`CuspForms(Gamma0(43), 2).basis()`),

    y₀ = f₀,   y₁ = f₁ − f₂,   y₂ = f₀ − 2f₁ − 2f₂   (the newform of 43a),

all with integral coefficients; YD_j y_j = Σₖ YC_jk Dₖ. They satisfy the plane quartic

    F = y₂⁴ + y₂²·q₂(y₀, y₁) + q₄(y₀, y₁),
    q₂ = 2y₀² + 8y₀y₁ + 16y₁²,   q₄ = −3y₀⁴ + 8y₀³y₁ + 16y₀²y₁² + 48y₀y₁³ + 64y₁⁴,

which is the model F43 of `explore-shift8/planequartics` with (x₀, x₁, x₂) = (y₂, y₀, y₁). The
Sturm length in weight 8 is 30 (index 44); the tables run below 30.

RankData: the three forms, the six quadratic monomials and the fourteen quartic monomials other
than y₂⁴ are linearly independent (integral sample inverses).
"""
from fractions import Fraction
from math import lcm
from pathlib import Path

from sage.all import (BrandtModule, CuspForms, Gamma0, QQ, ZZ, QuadraticForm, matrix, vector,
                      PolynomialRing)

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
NS = "Paper60.OpusBases.X43"
p = 43
INDEX = p + 1
S = 8 * INDEX // 12 + 1          # Sturm length in weight 8 (30)
assert S == 30
T = S - 1                        # theta counts through q^T
TSEL = 80                        # precision used to select the theta series
PREC = 200

# ---------------------------------------------------------------- Brandt theta series
Bm = BrandtModule(p)
ideals = Bm.right_ideals()
assert len(ideals) == 4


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
assert len(keys) == 7
chosen = [keys[0]]
V = matrix(QQ, 0, TSEL + 1)
for key in keys[1:]:
    row = matrix(QQ, 1, TSEL + 1, [key[n] - keys[0][n] for n in range(TSEL + 1)])
    V2 = V.stack(row)
    if V2.rank() > V.rank():
        V = V2
        chosen.append(key)
    if V.rank() == 3:
        break
assert V.rank() == 3 and len(chosen) == 4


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
jd = [[grams[k]["counts"][n] - grams[0]["counts"][n] for n in range(S)] for k in range(1, 4)]

# ---------------------------------------------------------------- the coordinates
fs = [f.qexp(PREC) for f in CuspForms(Gamma0(p), 2).basis()]
for j in range(3):
    assert fs[j].valuation() == j + 1 and all(fs[j][n] == int(n == j + 1) for n in range(4))
COMB = [(1, 0, 0), (0, 1, -1), (1, -2, -2)]
ys = [sum(c * f for c, f in zip(cmb, fs)) for cmb in COMB]
assert all(QQ(c).denominator() == 1 for y in ys for c in y.padded_list(PREC))
xs = [[int(y[n]) for n in range(S)] for y in ys]
assert xs[0][1] == 1
Dm = matrix(QQ, [[jd[k][n] for n in range(S)] for k in range(3)])
YC, YD = [], []
for j in range(3):
    c = Dm.solve_left(vector(QQ, xs[j]))
    d = lcm(*[int(QQ(t).denominator()) for t in c])
    YD.append(d)
    YC.append([int(t * d) for t in c])
    assert [sum(YC[j][k] * jd[k][n] for k in range(3)) for n in range(S)] == \
        [d * v for v in xs[j]]
# the same combinations reproduce y_j to high precision
th_long = [counts(pool[key], PREC - 1) for key in chosen]
for j in range(3):
    for n in range(PREC):
        v = sum(QQ(YC[j][k]) * (th_long[k + 1][n] - th_long[0][n]) for k in range(3)) / YD[j]
        assert v == ys[j][n]


def conv(a, b):
    return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(S)]


PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
QUADS = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (3, 3),
         (3, 4), (3, 5), (4, 5), (5, 5)]
EXPS = [(4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1),
        (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4)]
for m, (u, v) in enumerate(QUADS):
    e = [0, 0, 0]
    for i in PAIRS[u] + PAIRS[v]:
        e[i] += 1
    assert tuple(e) == EXPS[m]
jp = [conv(xs[a], xs[b]) for a, b in PAIRS]
jm = [conv(jp[u], jp[v]) for u, v in QUADS]

# ---------------------------------------------------------------- the quartic
R = PolynomialRing(QQ, "y0,y1,y2")
Y = R.gens()
Fq = (Y[2]**4 + 2*Y[0]**2*Y[2]**2 - 3*Y[0]**4 + 8*Y[0]*Y[1]*Y[2]**2 + 8*Y[0]**3*Y[1]
      + 16*Y[1]**2*Y[2]**2 + 16*Y[0]**2*Y[1]**2 + 48*Y[0]*Y[1]**3 + 64*Y[1]**4)
F43 = PolynomialRing(QQ, "x0,x1,x2")
X = F43.gens()
F43q = (X[0]**4 + 2*X[0]**2*X[1]**2 - 3*X[1]**4 + 8*X[0]**2*X[1]*X[2] + 8*X[1]**3*X[2]
        + 16*X[0]**2*X[2]**2 + 16*X[1]**2*X[2]**2 + 48*X[1]*X[2]**3 + 64*X[2]**4)
assert Fq == F43q(Y[2], Y[0], Y[1])
QC = [int(Fq.monomial_coefficient(Y[0]**a * Y[1]**b * Y[2]**c)) for (a, b, c) in EXPS]
assert QC[14] == 1
for n in range(S):
    assert sum(QC[m] * jm[m][n] for m in range(15)) == 0
yl = [y.add_bigoh(PREC) for y in ys]
assert Fq(*yl).is_zero()
# the quartic spans the relations of degree 4 (checked on q-expansions to PREC)
rows = []
for (a, b, c) in EXPS:
    s = (yl[0] ** a * yl[1] ** b * yl[2] ** c).padded_list(PREC)
    rows.append(s)
assert matrix(QQ, rows).left_kernel().dimension() == 1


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
A("/-! Generated by certificates/opusbases/x43/forms.py. Four Brandt-module theta series")
A("`θ₀, …, θ₃` of level 43 (even quaternary lattices of determinant `43²`), with representation")
A(f"counts through `q^{T}` certified by box enumeration; the coordinates `y₀ = f₀`, `y₁ = f₁ − f₂`,")
A("`y₂ = f₀ − 2f₁ − 2f₂` (`f_j = q^(j+1) + O(q⁴)` the echelon basis of `S₂(Γ₀(43))`) as")
A("combinations `YD_j y_j = Σₖ YC_jk (θₖ₊₁ − θ₀)`; the tables of `y_j`, of the six products")
A("`y_a y_b` (`pairs`) and of the fifteen quartic monomials (`quads`, exponents `quartExp`) below")
A(f"the weight-eight Sturm length {S}, and kernel checks of the combinations, of the products and of")
A("the quartic `y₂⁴ + 2y₀²y₂² − 3y₀⁴ + 8y₀y₁y₂² + 8y₀³y₁ + 16y₁²y₂² + 16y₀²y₁² + 48y₀y₁³ + 64y₁⁴`. -/\n")
A(f"namespace {NS}\n")
A("open Paper60.SectionSeven.Brandt")
A("open scoped Matrix\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"instance fact_prime_{p} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩\n")
for j, c in enumerate(grams):
    A(f"/-- The Gram matrix of `θ{'₀₁₂₃'[j]}`. -/")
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
A("/-- The four lattices. -/")
A(f"def grams : Fin 4 → CountedGram {p} {T} := ![th0, th1, th2, th3]\n")
A("/-- The coefficients of `Dₖ = θₖ₊₁ − θ₀`. -/")
A("def jd (k : Fin 3) : ℕ → ℤ := countDiff (grams k.succ) th0\n")
A("/-- Cauchy product of coefficient tables. -/")
A("def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2\n")
for j in range(3):
    A(arr(f"jy{j}", xs[j]))
A("def jy : Fin 3 → ℕ → ℤ := ![jy0, jy1, jy2]\n")
A("/-- `YD_j y_j = Σₖ YC_jk Dₖ`. -/")
A(f"def YC : Fin 3 → Fin 3 → ℤ := {mat(YC)}\n")
A(f"def YD : Fin 3 → ℤ := {vec(YD)}\n")
A(f"theorem y_check : ∀ (j : Fin 3) (n : Fin {S}), ∑ k, YC j k * jd k n = YD j * jy j n := by")
A("  decide +kernel\n")
A("/-- `y₀ = q + O(q²)`. -/")
A("theorem jy0_one : jy 0 1 = 1 := by decide\n")
A("/-- The six quadratic monomials `y_a y_b`, `a ≤ b`. -/")
A("def pairs : Fin 6 → Fin 3 × Fin 3 := ![" + ", ".join("(%d, %d)" % t for t in PAIRS) + "]\n")
for k in range(6):
    A(arr(f"jp{k}", jp[k]))
A("def jp : Fin 6 → ℕ → ℤ := ![" + ", ".join(f"jp{k}" for k in range(6)) + "]\n")
A(f"theorem pair_check : ∀ (a : Fin 6) (n : Fin {S}), conv (jy (pairs a).1) (jy (pairs a).2) n = jp a n := by")
A("  decide +kernel\n")
A("/-- The quartic monomial with index `m` (lexicographic order of exponents) is the")
A("product of the quadratic monomials `pairs (quads a).1` and `pairs (quads a).2`. -/")
A("def quads : Fin 15 → Fin 6 × Fin 6 := ![" + ", ".join("(%d, %d)" % t for t in QUADS) + "]\n")
A("/-- The exponents `(a, b, c)` of the quartic monomial `y₀ᵃ y₁ᵇ y₂ᶜ` with index `m`. -/")
A("def quartExp : Fin 15 → ℕ × ℕ × ℕ := ![" + ", ".join("(%d, %d, %d)" % t for t in EXPS) + "]\n")
for m in range(15):
    A(arr(f"jm{m}", jm[m]))
A("def jm : Fin 15 → ℕ → ℤ := ![" + ", ".join(f"jm{m}" for m in range(15)) + "]\n")
A(f"theorem quart_check : ∀ (a : Fin 15) (n : Fin {S}), conv (jp (quads a).1) (jp (quads a).2) n = jm a n := by")
A("  decide +kernel\n")
A(f"theorem quartic_check : ∀ n : Fin {S}, "
  + lin_int([(QC[m], "jm %d n" % m) for m in range(15)]) + " = 0 := by")
A("  decide +kernel\n")
A(f"end {NS}")
(root / "Paper60/OpusBases/X43").mkdir(parents=True, exist_ok=True)
(root / "Paper60/OpusBases/X43/Data.lean").write_text("\n".join(L) + "\n")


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
    return cols, Inv, d


secS, secInv, secD = certificate(xs, 1)
prodS, prodInv, prodD = certificate(jp, 2)
quartS, quartInv, quartD = certificate(jm[:14], 4)

L = []
A = L.append
A(f"import {NS}.Data\n")
A("/-! Generated by certificates/opusbases/x43/forms.py. Sample coefficients and integral inverses")
A("for the three forms `y_j`, the six quadratic monomials `pairs` and the fourteen quartic monomials")
A("`quads a`, `a < 14` (all but `y₂⁴`). The kernel checks the three inverses. -/")
A(f"namespace {NS}\n")
A(f"def secSample : Fin 3 → ℕ := {vec(secS)}")
A(f"def secInv : Fin 3 → Fin 3 → ℤ := {mat(secInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem secCheck : ∀ i j, ∑ k, jy i (secSample k) * secInv k j =")
A(f"    if i = j then {secD} else 0 := by")
A("  decide +kernel\n")
A(f"def prodSample : Fin 6 → ℕ := {vec(prodS)}")
A(f"def prodInv : Fin 6 → Fin 6 → ℤ := {mat(prodInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem prodCheck : ∀ i j, ∑ k, jp i (prodSample k) * prodInv k j =")
A(f"    if i = j then {prodD} else 0 := by")
A("  decide +kernel\n")
A(f"def quartSample : Fin 14 → ℕ := {vec(quartS)}")
A(f"def quartInv : Fin 14 → Fin 14 → ℤ := {mat(quartInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem quartCheck : ∀ i j, ∑ k, jm i.castSucc (quartSample k) * quartInv k j =")
A(f"    if i = j then {quartD} else 0 := by")
A("  decide +kernel\n")
A(f"theorem secSample_lt : ∀ k, secSample k < {S} := by decide")
A(f"theorem prodSample_lt : ∀ k, prodSample k < {S} := by decide")
A(f"theorem quartSample_lt : ∀ k, quartSample k < {S} := by decide\n")
A(f"end {NS}")
(root / "Paper60/OpusBases/X43/RankData.lean").write_text("\n".join(L) + "\n")

print("thetas:", [list(k[:12]) for k in chosen])
print("boxes:", [[2 * b + 1 for b in g["B"]] for g in grams])
print("YC =", YC, " YD =", YD)
print("quartic coefficients:", QC)
print("secD, prodD, quartD =", secD, prodD, quartD, " samples:", secS, prodS, quartS)
print("max |quartInv| =", max(abs(x) for row in quartInv for x in row))
