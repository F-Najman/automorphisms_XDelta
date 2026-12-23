"""X₀(34): Eichler-order theta series, the canonical plane quartic, rank certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/x34/forms.py` (Sage's Python). Writes
Paper60/OpusBases/X34/Data.lean and Paper60/OpusBases/X34/RankData.lean. Sage is used only to find
the data; every coefficient is checked in Lean.

S₂(Γ₀(34)) has dimension 3: the forms f(τ), f(2τ) with f the newform of 17a, and the newform of
34a. All of them are new at 17, so they are differences of theta series of an Eichler order of
level 2 in the definite quaternion algebra ramified at 17 and ∞ (class number 4). The lattices
I_a·Ī_b/(N(I_a)N(I_b)) (a, b over the right ideal classes; Gram matrix of 2·Nrd, LLL-reduced)
are even of determinant 34² with 34·G⁻¹ even, and give five distinct theta series. We take the
first one as θ₀ and, greedily, three further ones θ₁, θ₂, θ₃ whose differences Dₖ = θₖ − θ₀
span S₂(Γ₀(34)). Each θₖ is isometric to θ₀ modulo 34 (an `IsoCert`, found from Sage's p-adic
normal forms at 2 and 17 as in scripts/brandt/isocert.sage), so the Dₖ are cusp forms.

The coordinates are the Atkin–Lehner eigenforms, in terms of Sage's echelon basis
f₀ = q + …, f₁ = q² + …, f₂ = q³ + … of S₂(Γ₀(34)) (`CuspForms(Gamma0(34), 2).basis()`):

    y₀ = f₀ + f₁        = f(τ) + 2f(2τ)   (w₂ = +1, w₁₇ = −1),
    y₁ = f₀ + f₁ − 2f₂  = newform of 34a  (w₂ = −1, w₁₇ = +1),
    y₂ = f₀ − 3f₁       = f(τ) − 2f(2τ)   (w₂ = −1, w₁₇ = −1),

all with integral coefficients; YD_j y_j = Σₖ YC_jk Dₖ. They satisfy the plane quartic

    F = −y₀⁴ − 6y₀²y₁² + 8y₁⁴ − 8y₀²y₂² + 6y₁²y₂² + y₂⁴,

the model F34 of `explore-shift8/planequartics` with (x₀, x₁, x₂) = (y₀, y₁, y₂). The Sturm length
in weight 8 is 37 (index 54); the tables run below 37.

RankData: the three forms, the six quadratic monomials and the fourteen quartic monomials other
than y₂⁴ are linearly independent (integral sample inverses).
"""
from fractions import Fraction
from math import lcm
from pathlib import Path

from sage.all import (BrandtModule, CuspForms, Gamma0, QQ, ZZ, Zmod, QuadraticForm, matrix,
                      vector, PolynomialRing, factor, CRT, prod)
from sage.quadratic_forms.genera.normal_form import p_adic_normal_form

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
NS = "Paper60.OpusBases.X34"
N = 34
P = 17
INDEX = 54
assert Gamma0(N).index() == INDEX
S = 8 * INDEX // 12 + 1          # Sturm length in weight 8 (37)
assert S == 37
T = S - 1                        # theta counts through q^T
TSEL = 80                        # precision used to select the theta series
PREC = 200

# ---------------------------------------------------------------- Eichler theta series
Bm = BrandtModule(P, N // P)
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
        H = N * G.inverse()
        assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(4)) and G.det() == N ** 2
        assert all(x in ZZ for x in H.list()) and all(H[i, i] % 2 == 0 for i in range(4))
        key = tuple(counts(G, TSEL))
        if key not in pool:
            pool[key] = G
keys = list(pool)
assert len(keys) == 5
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


def iso_cert(G0, G1):
    """U, V, Y, E1, E2 with UᵀG0U − G1 = N(Y + Yᵀ), UV = 1 + N·E1, VU = 1 + N·E2
    (scripts/brandt/isocert.sage, `iso_cert_padic`)."""
    Us = []
    for p, e in factor(N):
        prec = e + 3
        D0, B0 = p_adic_normal_form(G0, p, precision=prec)
        D1, B1 = p_adic_normal_form(G1, p, precision=prec)
        assert D0 == D1, ("different local normal forms", p)
        Up = (B1.inverse() * B0).transpose()
        mod = p ** prec
        Us.append((matrix(ZZ, 4, 4, lambda i, j: ZZ(Up[i, j].lift()) % mod), mod))
    Mod = prod(m for u, m in Us)
    U = matrix(ZZ, 4, 4, lambda i, j: CRT([u[i, j] for u, m in Us], [m for u, m in Us]))
    U = U.apply_map(lambda x: x if x <= Mod // 2 else x - Mod)
    Vm = matrix(ZZ, matrix(Zmod(N), U).inverse())
    Vm = Vm.apply_map(lambda x: x if x <= N // 2 else x - N)
    X = U.transpose() * matrix(ZZ, G0) * U - matrix(ZZ, G1)
    assert all(X[i, j] % N == 0 for i in range(4) for j in range(4))
    assert all(X[i, i] % (2 * N) == 0 for i in range(4))
    Y = matrix(ZZ, 4, 4, lambda i, j: X[i, j] // N if i < j else (X[i, i] // (2 * N) if i == j else 0))
    assert X == N * (Y + Y.transpose())
    E1 = (U * Vm - 1) / N
    E2 = (Vm * U - 1) / N
    assert all(x in ZZ for x in E1.list() + E2.list())
    return U, Vm, Y, matrix(ZZ, E1), matrix(ZZ, E2)


grams = []
for key in chosen:
    G = pool[key]
    H = matrix(ZZ, N * G.inverse())
    Bv = []
    for i in range(4):
        b = 0
        while not (H[i, i] * 2 * T < N * (b + 1) ** 2):
            b += 1
        Bv.append(b)
    U, D = ldl(G)
    grams.append(dict(G=G, H=H, U=U, D=D, B=Bv, counts=counts(G, T)))
isos = [iso_cert(grams[0]["G"], grams[k]["G"]) for k in range(1, 4)]
jd = [[grams[k]["counts"][n] - grams[0]["counts"][n] for n in range(S)] for k in range(1, 4)]

# ---------------------------------------------------------------- the coordinates
fs = [f.qexp(PREC) for f in CuspForms(Gamma0(N), 2).basis()]
for j in range(3):
    assert fs[j].valuation() == j + 1 and all(fs[j][n] == int(n == j + 1) for n in range(4))
COMB = [(1, 1, 0), (1, 1, -2), (1, -3, 0)]
ys = [sum(c * f for c, f in zip(cmb, fs)) for cmb in COMB]
assert all(QQ(c).denominator() == 1 for y in ys for c in y.padded_list(PREC))
# y₀, y₂ = f(τ) ± 2f(2τ) for the newform f of 17a; y₁ is the newform of 34a
f17 = CuspForms(Gamma0(17), 2).basis()[0].qexp(PREC)
f17v = f17.V(2)
assert ys[0] == f17 + 2 * f17v and ys[2] == f17 - 2 * f17v
assert all(ys[1][n] == c for n, c in [(1, 1), (2, 1), (3, -2), (5, 0), (7, -4)])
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
Fq = (-Y[0]**4 - 6*Y[0]**2*Y[1]**2 + 8*Y[1]**4 - 8*Y[0]**2*Y[2]**2 + 6*Y[1]**2*Y[2]**2
      + Y[2]**4)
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
A("import Paper60.SectionSeven.Brandt.GramLevel\n")
A("/-! Generated by certificates/opusbases/x34/forms.py. Four theta series `θ₀, …, θ₃` of an")
A("Eichler order of level 2 in the quaternion algebra ramified at 17 and ∞ (even quaternary")
A("lattices of determinant `34²` with `34·G⁻¹` even), with representation counts through")
A(f"`q^{T}` certified by box enumeration, and isometries `θ₀ ≅ θₖ` modulo 34 (`IsoCert`); the")
A("coordinates `y₀ = f₀ + f₁`, `y₁ = f₀ + f₁ − 2f₂`, `y₂ = f₀ − 3f₁` (`f_j = q^(j+1) + O(q⁴)` the")
A("echelon basis of `S₂(Γ₀(34))`; `y₀, y₂ = f(τ) ± 2f(2τ)` for the newform `f` of 17a, `y₁` the")
A("newform of 34a) as combinations `YD_j y_j = Σₖ YC_jk (θₖ₊₁ − θ₀)`; the tables of `y_j`, of the")
A("six products `y_a y_b` (`pairs`) and of the fifteen quartic monomials (`quads`, exponents")
A(f"`quartExp`) below the weight-eight Sturm length {S}, and kernel checks of the combinations, of")
A("the products and of the quartic `−y₀⁴ − 6y₀²y₁² + 8y₁⁴ − 8y₀²y₂² + 6y₁²y₂² + y₂⁴`. -/\n")
A(f"namespace {NS}\n")
A("open Paper60.SectionSeven.Brandt")
A("open scoped Matrix\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"instance neZero_{N} : NeZero {N} := ⟨by norm_num⟩\n")
for j, c in enumerate(grams):
    A(f"/-- The Gram matrix of `θ{'₀₁₂₃'[j]}`. -/")
    A(f"def th{j} : CountedLevelGram {N} {T} where")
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
for k, (U, Vm, Yc, E1, E2) in enumerate(isos):
    A(f"/-- `θ₀ ≅ θ{'₁₂₃'[k]}` modulo {N}. -/")
    A(f"def iso{k + 1} : IsoCert th0.G th{k + 1}.G {N} where")
    A(f"  U := {imat(U.rows())}")
    A(f"  V := {imat(Vm.rows())}")
    A(f"  Y := {imat(Yc.rows())}")
    A(f"  E₁ := {imat(E1.rows())}")
    A(f"  E₂ := {imat(E2.rows())}")
    A("  quad := by decide +kernel")
    A("  inv₁ := by decide +kernel")
    A("  inv₂ := by decide +kernel\n")
A("/-- The coefficients of `Dₖ = θₖ₊₁ − θ₀`. -/")
A("def jd : Fin 3 → ℕ → ℤ :=")
A("  ![countDiffL th1 th0, countDiffL th2 th0, countDiffL th3 th0]\n")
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
(root / "Paper60/OpusBases/X34").mkdir(parents=True, exist_ok=True)
(root / "Paper60/OpusBases/X34/Data.lean").write_text("\n".join(L) + "\n")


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
A("/-! Generated by certificates/opusbases/x34/forms.py. Sample coefficients and integral inverses")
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
(root / "Paper60/OpusBases/X34/RankData.lean").write_text("\n".join(L) + "\n")

print("thetas:", [list(k[:12]) for k in chosen])
print("boxes:", [[2 * b + 1 for b in g["B"]] for g in grams])
print("YC =", YC, " YD =", YD)
print("quartic coefficients:", QC)
print("secD, prodD, quartD =", secD, prodD, quartD, " samples:", secS, prodS, quartS)
print("max |quartInv| =", max(abs(x) for row in quartInv for x in row))
