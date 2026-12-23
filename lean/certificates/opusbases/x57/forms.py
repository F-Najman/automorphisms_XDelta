"""X₀(57): Eichler-order theta series, the canonical net of quadrics, rank certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/x57/forms.py` (Sage's Python). Writes
Paper60/OpusBases/X57/Data.lean and Paper60/OpusBases/X57/RankData.lean. Sage is used only to find
the data; every coefficient is checked in Lean.

S₂(Γ₀(57)) has dimension 5: the forms f(τ), f(3τ) with f the newform of 19a, and the newforms of
57a, 57b, 57c. All of them are new at 19, so they are differences of theta series of an Eichler
order of level 3 in the definite quaternion algebra ramified at 19 and ∞ (class number 6). The
lattices I_a·Ī_b/(N(I_a)N(I_b)) (a, b over the right ideal classes; Gram matrix of 2·Nrd,
LLL-reduced) are even of determinant 57² with 57·G⁻¹ even. We take the first theta series as θ₀
and, greedily, five further ones θ₁, …, θ₅ whose differences Dₖ = θₖ − θ₀ span S₂(Γ₀(57)). Each θₖ
is isometric to θ₀ modulo 57 (an `IsoCert`, from Sage's p-adic normal forms at 3 and 19 as in
scripts/brandt/isocert.sage), so the Dₖ are cusp forms.

The coordinates are the Atkin–Lehner eigenforms (eigenvalues of w₃, w₁₉ in Sage's convention)

    y₀ = 57a (+, +),  y₁ = 57b (−, +),  y₂ = 57c (−, +),
    y₃ = f(τ) + 3f(3τ) (+, −),  y₄ = f(τ) − 3f(3τ) (−, −),

all with integral coefficients; YD_j y_j = Σₖ YC_jk Dₖ. They satisfy the three quadrics

    R₁ = 12y₀² − 40y₁y₂ + 4y₂² + 17y₃² + 7y₄²,
    R₂ = y₀y₁ − 4y₀y₂ + 3y₃y₄,
    R₃ = 4y₁² − 8y₁y₂ + 4y₂² − 3y₃² + 3y₄²,

which span the quadratic relations (checked on q-expansions to high precision). The Sturm length
in weight 4 is 27 (index 80); the tables run below 27.

RankData: the five forms and the twelve quadratic monomials other than y₀², y₀y₁, y₁² are
linearly independent (integral sample inverses).
"""
from fractions import Fraction
from math import lcm
from pathlib import Path

from sage.all import (BrandtModule, CuspForms, Newforms, Gamma0, QQ, ZZ, Zmod, QuadraticForm,
                      matrix, vector, PolynomialRing, factor, CRT, prod)
from sage.quadratic_forms.genera.normal_form import p_adic_normal_form

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
NS = "Paper60.OpusBases.X57"
N = 57
P = 19
INDEX = 80
assert Gamma0(N).index() == INDEX
S = 4 * INDEX // 12 + 1          # Sturm length in weight 4 (27)
assert S == 27
T = S - 1                        # theta counts through q^T
TSEL = 80                        # precision used to select the theta series
PREC = 300
G_DIM = 5

# ---------------------------------------------------------------- Eichler theta series
Bm = BrandtModule(P, N // P)
ideals = Bm.right_ideals()
assert len(ideals) == 6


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
chosen = [keys[0]]
V = matrix(QQ, 0, TSEL + 1)
for key in keys[1:]:
    row = matrix(QQ, 1, TSEL + 1, [key[n] - keys[0][n] for n in range(TSEL + 1)])
    V2 = V.stack(row)
    if V2.rank() > V.rank():
        V = V2
        chosen.append(key)
    if V.rank() == G_DIM:
        break
assert V.rank() == G_DIM and len(chosen) == G_DIM + 1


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
isos = [iso_cert(grams[0]["G"], grams[k]["G"]) for k in range(1, G_DIM + 1)]
jd = [[grams[k]["counts"][n] - grams[0]["counts"][n] for n in range(S)]
      for k in range(1, G_DIM + 1)]

# ---------------------------------------------------------------- the coordinates
fs = [f.qexp(PREC) for f in CuspForms(Gamma0(N), 2).basis()]
for j in range(G_DIM):
    assert fs[j].valuation() == j + 1 and all(fs[j][n] == int(n == j + 1) for n in range(G_DIM + 1))
COMB = [(1, -2, -1, 2, -3), (1, -2, 1, 2, 1), (1, 1, 1, -1, -2), (1, 0, 1, -2, 3),
        (1, 0, -5, -2, 3)]
ys = [sum(c * f for c, f in zip(cmb, fs)) for cmb in COMB]
assert all(QQ(c).denominator() == 1 for y in ys for c in y.padded_list(PREC))
# y₀, y₁, y₂ are the newforms 57a, 57b, 57c; y₃, y₄ = f(τ) ± 3f(3τ) for the newform f of 19a
nfs = Newforms(N)
assert len(nfs) == 3
for j in range(3):
    assert ys[j] == nfs[j].qexp(PREC)
assert [(g.atkin_lehner_eigenvalue(3), g.atkin_lehner_eigenvalue(19)) for g in nfs] == \
    [(1, 1), (-1, 1), (-1, 1)]
f19 = CuspForms(Gamma0(19), 2).basis()[0].qexp(PREC)
f19v = f19.V(3)
assert ys[3] == f19 + 3 * f19v and ys[4] == f19 - 3 * f19v
xs = [[int(y[n]) for n in range(S)] for y in ys]
assert xs[0][1] == 1
Dm = matrix(QQ, [[jd[k][n] for n in range(S)] for k in range(G_DIM)])
YC, YD = [], []
for j in range(G_DIM):
    c = Dm.solve_left(vector(QQ, xs[j]))
    d = lcm(*[int(QQ(t).denominator()) for t in c])
    YD.append(d)
    YC.append([int(t * d) for t in c])
    assert [sum(YC[j][k] * jd[k][n] for k in range(G_DIM)) for n in range(S)] == \
        [d * v for v in xs[j]]
# the same combinations reproduce y_j to high precision
th_long = [counts(pool[key], PREC - 1) for key in chosen]
for j in range(G_DIM):
    for n in range(PREC):
        v = sum(QQ(YC[j][k]) * (th_long[k + 1][n] - th_long[0][n]) for k in range(G_DIM)) / YD[j]
        assert v == ys[j][n]


def conv(a, b):
    return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(S)]


PAIRS = [(i, j) for i in range(5) for j in range(i, 5)]
jp = [conv(xs[a], xs[b]) for a, b in PAIRS]

# ---------------------------------------------------------------- the quadrics
R = PolynomialRing(QQ, "y0,y1,y2,y3,y4")
Y = R.gens()
RELS = [12*Y[0]**2 - 40*Y[1]*Y[2] + 4*Y[2]**2 + 17*Y[3]**2 + 7*Y[4]**2,
        Y[0]*Y[1] - 4*Y[0]*Y[2] + 3*Y[3]*Y[4],
        4*Y[1]**2 - 8*Y[1]*Y[2] + 4*Y[2]**2 - 3*Y[3]**2 + 3*Y[4]**2]
RC = [[int(Rl.monomial_coefficient(Y[a] * Y[b])) for (a, b) in PAIRS] for Rl in RELS]
for rc in RC:
    for n in range(S):
        assert sum(rc[m] * jp[m][n] for m in range(15)) == 0
yl = [y.add_bigoh(PREC) for y in ys]
for Rl in RELS:
    assert Rl(*yl).is_zero()
# the three quadrics span the relations of degree 2 (checked on q-expansions to PREC)
rows = [(yl[a] * yl[b]).padded_list(PREC) for (a, b) in PAIRS]
assert matrix(QQ, rows).left_kernel().dimension() == 3
# the twelve selected monomials: all but y₀² (0), y₀y₁ (1), y₁² (5)
SEL = [m for m in range(15) if m not in (0, 1, 5)]
assert len(SEL) == 12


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


SUB = "₀₁₂₃₄₅"

# ---------------------------------------------------------------- Data.lean
L = []
A = L.append
A("import Paper60.SectionSeven.Brandt.GramLevel\n")
A("/-! Generated by certificates/opusbases/x57/forms.py. Six theta series `θ₀, …, θ₅` of an")
A("Eichler order of level 3 in the quaternion algebra ramified at 19 and ∞ (even quaternary")
A("lattices of determinant `57²` with `57·G⁻¹` even), with representation counts through")
A(f"`q^{T}` certified by box enumeration, and isometries `θ₀ ≅ θₖ` modulo 57 (`IsoCert`); the")
A("Atkin–Lehner eigenforms `y₀, y₁, y₂` (the newforms 57a, 57b, 57c) and `y₃, y₄ = f(τ) ± 3f(3τ)`")
A("(`f` the newform of 19a) as combinations `YD_j y_j = Σₖ YC_jk (θₖ₊₁ − θ₀)`; the tables of `y_j`")
A(f"and of the fifteen products `y_a y_b` (`pairs`) below the weight-four Sturm length {S}, and")
A("kernel checks of the combinations, of the products and of the three quadrics")
A("`R₁ = 12y₀² − 40y₁y₂ + 4y₂² + 17y₃² + 7y₄²`, `R₂ = y₀y₁ − 4y₀y₂ + 3y₃y₄`,")
A("`R₃ = 4y₁² − 8y₁y₂ + 4y₂² − 3y₃² + 3y₄²`. -/\n")
A(f"namespace {NS}\n")
A("open Paper60.SectionSeven.Brandt")
A("open scoped Matrix\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"instance neZero_{N} : NeZero {N} := ⟨by norm_num⟩\n")
for j, c in enumerate(grams):
    A(f"/-- The Gram matrix of `θ{SUB[j]}`. -/")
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
    A(f"/-- `θ₀ ≅ θ{SUB[k + 1]}` modulo {N}. -/")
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
A(f"def jd : Fin {G_DIM} → ℕ → ℤ :=")
A("  ![" + ", ".join(f"countDiffL th{k} th0" for k in range(1, G_DIM + 1)) + "]\n")
A("/-- Cauchy product of coefficient tables. -/")
A("def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2\n")
for j in range(G_DIM):
    A(arr(f"jy{j}", xs[j]))
A(f"def jy : Fin {G_DIM} → ℕ → ℤ := ![" + ", ".join(f"jy{j}" for j in range(G_DIM)) + "]\n")
A("/-- `YD_j y_j = Σₖ YC_jk Dₖ`. -/")
A(f"def YC : Fin {G_DIM} → Fin {G_DIM} → ℤ := {mat(YC)}\n")
A(f"def YD : Fin {G_DIM} → ℤ := {vec(YD)}\n")
A(f"theorem y_check : ∀ (j : Fin {G_DIM}) (n : Fin {S}), ∑ k, YC j k * jd k n = YD j * jy j n := by")
A("  decide +kernel\n")
A("/-- `y₀ = q + O(q²)`. -/")
A("theorem jy0_one : jy 0 1 = 1 := by decide\n")
A("/-- The fifteen quadratic monomials `y_a y_b`, `a ≤ b`, in lexicographic order. -/")
A("def pairs : Fin 15 → Fin 5 × Fin 5 := ![" + ", ".join("(%d, %d)" % t for t in PAIRS) + "]\n")
for k in range(15):
    A(arr(f"jp{k}", jp[k]))
A("def jp : Fin 15 → ℕ → ℤ := ![" + ", ".join(f"jp{k}" for k in range(15)) + "]\n")
A(f"theorem pair_check : ∀ (a : Fin 15) (n : Fin {S}), conv (jy (pairs a).1) (jy (pairs a).2) n = jp a n := by")
A("  decide +kernel\n")
for i, rc in enumerate(RC):
    A(f"theorem rel{i + 1}_check : ∀ n : Fin {S}, "
      + lin_int([(rc[m], "jp %d n" % m) for m in range(15)]) + " = 0 := by")
    A("  decide +kernel\n")
A(f"end {NS}")
(root / "Paper60/OpusBases/X57").mkdir(parents=True, exist_ok=True)
(root / "Paper60/OpusBases/X57/Data.lean").write_text("\n".join(L) + "\n")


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
prodS, prodInv, prodD = certificate([jp[m] for m in SEL], 2)

L = []
A = L.append
A(f"import {NS}.Data\n")
A("/-! Generated by certificates/opusbases/x57/forms.py. Sample coefficients and integral inverses")
A("for the five forms `y_j` and the twelve quadratic monomials `pairs (sel a)` (all but `y₀²`,")
A("`y₀y₁`, `y₁²`). The kernel checks the two inverses. -/")
A(f"namespace {NS}\n")
A("/-- The twelve quadratic monomials other than `y₀²`, `y₀y₁`, `y₁²`. -/")
A(f"def sel : Fin 12 → Fin 15 := {vec(SEL)}\n")
A(f"def secSample : Fin {G_DIM} → ℕ := {vec(secS)}")
A(f"def secInv : Fin {G_DIM} → Fin {G_DIM} → ℤ := {mat(secInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem secCheck : ∀ i j, ∑ k, jy i (secSample k) * secInv k j =")
A(f"    if i = j then {secD} else 0 := by")
A("  decide +kernel\n")
A(f"def prodSample : Fin 12 → ℕ := {vec(prodS)}")
A(f"def prodInv : Fin 12 → Fin 12 → ℤ := {mat(prodInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem prodCheck : ∀ i j, ∑ k, jp (sel i) (prodSample k) * prodInv k j =")
A(f"    if i = j then {prodD} else 0 := by")
A("  decide +kernel\n")
A(f"theorem secSample_lt : ∀ k, secSample k < {S} := by decide")
A(f"theorem prodSample_lt : ∀ k, prodSample k < {S} := by decide\n")
A(f"end {NS}")
(root / "Paper60/OpusBases/X57/RankData.lean").write_text("\n".join(L) + "\n")

print("thetas:", [list(k[:12]) for k in chosen])
print("boxes:", [[2 * b + 1 for b in g["B"]] for g in grams])
print("YC =", YC, " YD =", YD)
print("relations:", RC)
print("secD, prodD =", secD, prodD, " samples:", secS, prodS)
print("max |prodInv| =", max(abs(x) for row in prodInv for x in row))
