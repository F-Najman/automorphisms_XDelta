"""X₀(69): a basis of S₂(Γ₀(69)) from weight-one products and one theta difference.

Run from lean/ with `python3 -I -B certificates/opusbases/x69/forms.py` (Sage's Python). Writes
Paper60/OpusBases/X69/{EtaData,ProdData,ThetaData,Data,RankData}.lean. Sage is used only to find
the data; every coefficient is checked in Lean.

S₂(Γ₀(69)) has dimension 7: the oldforms f(τ), f(3τ) (f in the two-dimensional S₂(Γ₀(23))) and
the newforms 69a (rational) and 69b (two conjugate forms over ℚ(√5)).

* Weight one, character χ = (·/23) = (−23/·) on Γ₀(69): the cusp forms W₁ = η(τ)η(23τ),
  W₃ = η(3τ)η(69τ) (eta quotients) and the Eisenstein series E_t = 2E₁^{1,χ}(tτ), t = 1, 3
  (E_t = 3 + 2 Σ_{m ≥ 1} (Σ_{d ∣ m} χ(d)) q^{tm}, since B₁,χ = −h(−23) = −3).
* The products W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁ are cusp forms on Γ₀(69) with trivial character.
  They span a six-dimensional space (3W₃E₃ = −2W₁² + 6W₃² + W₁E₁ − W₁E₃ + W₃E₁; all ten products
  of the four weight-one forms reach only nine dimensions of M₂(Γ₀(69))); this space is the
  w₂₃ = −1 eigenspace and misses the newform 69a (w₂₃ = +1).
* 69a comes from the quaternion algebra ramified at 23 and ∞: the Eichler order of level 3 has
  class number 8 (Sage's `BrandtModule(23, 3)`), and the lattices I_a Ī_b/(N(I_a)N(I_b)) (Gram
  matrix of 2·Nrd, LLL-reduced) are even of determinant 69² with 69·G⁻¹ even. We pick two of them,
  θ₀ (split: x² + xy + 6y² ⊥ 3(2z² − zw + 3w²)) and θ₁, with small enumeration boxes and with
  θ₁ − θ₀ = −69a + (a combination of the six products). θ₁ ≅ θ₀ modulo 69 (an `IsoCert`), so
  θ₁ − θ₀ is a cusp form (`thetaDiffL`).

Base forms b = (W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁, θ₁ − θ₀), with coefficient tables through
q^T, T = 300 (eta Euler certificates, divisor sums, Cauchy products, box counts).

Coordinates (`jy`): y₀ = 69a, and y₁, …, y₆ the echelon basis of the six-dimensional product
space (y_j = q^j + O(q⁷)); YD_j y_j = Σᵢ YC_ji bᵢ. All seven have integral coefficients.

RankData: sample coefficients and integral inverses for the seven base forms and the seven y_j.
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import sys

from sage.all import (BrandtModule, CuspForms, Gamma0, QQ, ZZ, Zmod, QuadraticForm, matrix, vector,
                      factor, CRT, prod, kronecker_symbol, divisors)
from sage.quadratic_forms.genera.normal_form import p_adic_normal_form

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step  # noqa: E402

NS = "Paper60.OpusBases.X69"
N = 69
DIVS = [1, 3, 23, 69]
INDEX = 96
assert Gamma0(N).index() == INDEX
T = 300                          # tables for n ≤ T
L1 = T + 1                       # table length
G_DIM = 7

# ---------------------------------------------------------------- weight one
ETA = [[1, 0, 1, 0],             # W₁ = η(τ)η(23τ)
       [0, 1, 0, 1]]             # W₃ = η(3τ)η(69τ)
NE = len(ETA)


def cusp_orders(e):
    return [Fraction(N, 24) * sum(Fraction(gcd(c, d) ** 2 * a, gcd(c, N // c) * c * d)
                                  for d, a in zip(DIVS, e)) for c in DIVS]


for e in ETA:
    assert sum(e) == 2
    assert sum(d * a for d, a in zip(DIVS, e)) % 24 == 0
    assert sum((N // d) * a for d, a in zip(DIVS, e)) % 24 == 0
    assert all(v > 0 for v in cusp_orders(e))
orders = [sum(d * a for d, a in zip(DIVS, e)) // 24 for e in ETA]
assert orders == [1, 3]

wj = []
stage_rows = []
for i, e in enumerate(ETA):
    row = [int(j == orders[i]) for j in range(T + 1)]
    rows = []
    for d, a in zip(DIVS, e):
        for _ in range(abs(a)):
            row = euler_step(row, d, a > 0)
            rows.append((d, a > 0, list(row)))
    stage_rows.append(rows)
    wj.append(row)


def chi(d):
    return int(kronecker_symbol(-23, d))


CHI = [chi(d) for d in range(23)]
assert all(CHI[d] == (1 if any((x * x - d) % 23 == 0 for x in range(23)) else -1)
           for d in range(1, 23))


def eZ(t, n):
    if n == 0:
        return 3
    if n % t:
        return 0
    m = n // t
    return 2 * sum(CHI[d % 23] for d in range(1, m + 1) if m % d == 0)


E1 = [eZ(1, n) for n in range(L1)]
E3 = [eZ(3, n) for n in range(L1)]


def conv(x, z, L=L1):
    return [sum(x[k] * z[n - k] for k in range(n + 1)) for n in range(L)]


W1, W3 = wj
PRODS = [("W₁²", W1, W1, "0 0"), ("W₁W₃", W1, W3, "0 1"), ("W₃²", W3, W3, "1 1"),
         ("W₁E₁", W1, E1, "0 E1"), ("W₁E₃", W1, E3, "0 E3"), ("W₃E₁", W3, E1, "1 E1")]
jP = [conv(a, b) for _, a, b, _ in PRODS]
W3E3 = conv(W3, E3)
assert all(3 * W3E3[n] == -2 * jP[0][n] + 6 * jP[2][n] + jP[3][n] - jP[4][n] + jP[5][n]
           for n in range(L1))

# ---------------------------------------------------------------- the theta difference
Bm = BrandtModule(23, 3)
ideals = Bm.right_ideals()
assert len(ideals) == 8


def gram_of(J, scale):
    e = J.basis()
    G = matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / scale)
    G = matrix(ZZ, G)
    U = G.LLL_gram()
    return U.transpose() * G * U


def counts(G, n):
    th = QuadraticForm(ZZ, G).theta_series(n + 1)
    return [int(c) for c in th.padded_list(n + 1)]


TSEL = 60
pool = {}
for a in ideals:
    for b in ideals:
        G = gram_of(a * b.conjugate(), a.norm() * b.norm())
        Hm = N * G.inverse()
        assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(4)) and G.det() == N ** 2
        assert all(x in ZZ for x in Hm.list()) and all(Hm[i, i] % 2 == 0 for i in range(4))
        key = tuple(counts(G, TSEL))
        if key not in pool:
            pool[key] = G
assert len(pool) == 19
G0 = matrix(ZZ, 4, 4, [2, 1, 0, 0, 1, 12, 0, 0, 0, 0, 12, -3, 0, 0, -3, 18])
G1 = matrix(ZZ, 4, 4, [2, 0, -1, 1, 0, 4, -1, 2, -1, -1, 18, -1, 1, 2, -1, 36])
assert G0 in pool.values() and G1 in pool.values()


def box(G):
    H = matrix(ZZ, N * G.inverse())
    Bv = []
    for i in range(4):
        b = 0
        while not (H[i, i] * 2 * T < N * (b + 1) ** 2):
            b += 1
        Bv.append(b)
    return H, Bv


def ldl(G):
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
    (as certificates/opusbases/x57/forms.py)."""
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
for G in (G0, G1):
    H, Bv = box(G)
    U, D = ldl(G)
    grams.append(dict(G=G, H=H, U=U, D=D, B=Bv, counts=counts(G, T)))
iso = iso_cert(G0, G1)
jD = [grams[1]["counts"][n] - grams[0]["counts"][n] for n in range(L1)]
jb = jP + [jD]

# ---------------------------------------------------------------- the coordinates
SB = CuspForms(Gamma0(N), 2)
nf = [f for f in SB.newforms('a') if f.hecke_eigenvalue_field() == QQ]
assert len(nf) == 1
f69a = [int(nf[0][n]) for n in range(L1)]
assert f69a[:12] == [0, 1, 1, 1, -1, 0, 1, -2, -3, 1, 0, 4]
Mprod = matrix(QQ, jP)
ech = Mprod.echelon_form()
minus = [[int(x) for x in r] for r in ech.rows()]
assert all(QQ(x).denominator() == 1 for r in ech.rows() for x in r)
for j in range(6):
    assert all(minus[j][n] == int(n == j + 1) for n in range(7))
ys = [f69a] + minus
Bmat = matrix(QQ, jb)
assert Bmat.rank() == G_DIM
YC, YD = [], []
for j in range(G_DIM):
    c = Bmat.solve_left(vector(QQ, ys[j]))
    d = lcm(*[int(QQ(t).denominator()) for t in c])
    YD.append(d)
    YC.append([int(t * d) for t in c])
    assert [sum(YC[j][i] * jb[i][n] for i in range(G_DIM)) for n in range(L1)] == \
        [d * v for v in ys[j]]
# the seven forms are a basis of S₂(Γ₀(69)) (checked on q-expansions to T)
SBm = matrix(QQ, [[f[n] for n in range(L1)] for f in SB.q_expansion_basis(L1)])
assert SBm.row_space() == Bmat.row_space()
assert YC[0][6] != 0

# ---------------------------------------------------------------- Lean helpers


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def mat(Mx):
    return "![" + ", ".join(vec(row) for row in Mx) + "]"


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


SUB = "₀₁₂₃₄₅₆"

# ---------------------------------------------------------------- Lean modules
# Tables are packed jets (`decode w v n`, constant-time access in the kernel); every table check
# is a `Bool` conjunction over `List.range` (`allRange`), converted by `of_allRange`.


def pj(name, v, doc=None):
    out = f"/-- {doc} -/\n" if doc else ""
    return out + f"def {name} : ℕ → ℤ := {packed_jet(list(v))}\n"


def check(name, lhs, rhs, L=L1, private=False):
    pre = "private " if private else ""
    return (f"{pre}theorem {name} : ∀ n < {L}, {lhs} n = {rhs} n :=\n"
            f"  of_allRange (by decide +kernel : allRange {L} ({lhs}) ({rhs}) = true)\n")


HEADER = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000\n"]

# ---- EtaData.lean
Lines = []
A = Lines.append
A("import Paper60.SectionSeven.ResidualPackedEta\n")
A("/-! Generated by certificates/opusbases/x69/forms.py. The weight-one eta quotients")
A(f"`W₁ = η(τ)η(23τ)` and `W₃ = η(3τ)η(69τ)` with their `q`-expansions through `q^{T}` (Euler")
A("certificates, one sparse pentagonal stage per eta factor), and the `Bool` table checks")
A("`allRange` used by all X₀(69) data modules. -/\n")
A(f"namespace {NS}")
A("open Paper60.SectionSeven.Residual")
A("open PowerSeries\n")
A("/-- `f n = g n` for all `n < L`, as a `Bool`. -/")
A("def allRange (L : ℕ) (f g : ℕ → ℤ) : Bool := (List.range L).all fun n ↦ f n == g n\n")
A("theorem of_allRange {L : ℕ} {f g : ℕ → ℤ} (h : allRange L f g = true) : ∀ n < L, f n = g n := by")
A("  intro n hn")
A("  have := List.all_eq_true.mp h n (List.mem_range.mpr hn)")
A("  exact beq_iff_eq.mp this\n")
A("theorem of_allRange_fin {L : ℕ} {f g : ℕ → ℤ} (h : allRange (L + 1) f g = true) :")
A("    ∀ n : Fin (L + 1), f n = g n := fun n ↦ of_allRange h n n.2\n")
Lines += HEADER
A(f"/-- Exponents of `W₁ = η₁η₂₃` and `W₃ = η₃η₆₉` at the divisors of {N}. -/")
A(f"def etaExponent (i : Fin {NE}) (d : ℕ) : ℤ :=")
A("  match d with")
for d, col in zip(DIVS, zip(*ETA)):
    A(f"  | {d} => {vec(col)} i")
A("  | _ => 0\n")
A(f"def etaOrder : Fin {NE} → ℕ := {vec(orders)}\n")
A("theorem eta_order_infinity :")
A(f"    ∀ i : Fin {NE}, ∑ d ∈ ({N} : ℕ).divisors, (d : ℤ) * etaExponent i d = 24 * (etaOrder i : ℤ) := by")
A("  decide +kernel\n")
A(f"noncomputable def etaSeries (i : Fin {NE}) : PowerSeries ℤ :=")
A(f"  etaEulerSeries {N} (etaExponent i) (etaOrder i)\n")
A(f"private def ds : List ℕ := [{','.join(map(str, DIVS))}]\n")
final = []
for i in range(NE):
    names = [f"(jetMonomial (etaOrder {i}))"]
    chks = []
    for j, (d, pos, row) in enumerate(stage_rows[i]):
        names.append(f"eta{i}_{j}")
        a, b = names[-2:] if pos else names[-2:][::-1]
        A(f"private def {names[-1]} : PackedJet := {packed_jet(row)}")
        A(f"private theorem etaCheck{i}_{j} : ∀ n : Fin {L1}, sparseCoefficient {d} {a} n = {b} n :=")
        A(f"  of_allRange_fin (by decide +kernel : allRange {L1} (sparseCoefficient {d} {a}) {b} = true)\n")
        chks.extend(["by decide", f"etaCheck{i}_{j}"])
    A(f"private theorem etaRow{i} (n : ℕ) (hn : n ≤ {T}) :")
    A(f"    coeff n (etaSeries {i}) = {names[-1]} n :=")
    A(f"  etaCoeff_of_stages (precision := {T}) (N := {N}) (by decide)")
    A(f"    ds (etaExponent {i}) (etaOrder {i}) (by decide) (by decide)")
    A(f"    [{', '.join(names[1:-1])}] {names[-1]} ⟨{', '.join(chks)}, trivial⟩ n hn\n")
    final.append(names[-1])
A(f"/-- The coefficients of `W₁`, `W₃` (packed). -/")
A(f"def etaJet : Fin {NE} → ℕ → ℤ := {vec(final)}\n")
A(f"theorem etaJet_coeff (i : Fin {NE}) (n : ℕ) (hn : n ≤ {T}) : coeff n (etaSeries i) = etaJet i n := by")
A("  fin_cases i")
for i in range(NE):
    A(f"  · exact etaRow{i} _ hn")
A("")
A(f"end {NS}")
(root / "Paper60/OpusBases/X69").mkdir(parents=True, exist_ok=True)
(root / "Paper60/OpusBases/X69/EtaData.lean").write_text("\n".join(Lines) + "\n")

# ---- ProdData.lean
Lines = []
A = Lines.append
A(f"import {NS}.EtaData\n")
A("/-! Generated by certificates/opusbases/x69/forms.py. The weight-one Eisenstein series")
A("`E_t = 2E₁^(1,χ)(tτ)`, `t = 1, 3`, `χ = (·/23)` (`eZ t n`: `3` at `n = 0`, `2 Σ_{d ∣ n/t} χ(d)`")
A("when `t ∣ n`), and the six products `W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁` (Cauchy products), as")
A(f"packed tables through `q^{T}`. -/\n")
A(f"namespace {NS}")
A("open Paper60.SectionSeven.Residual\n")
Lines += HEADER
A("/-- The Legendre symbol `(d/23) = (−23/d)`. -/")
A("def chiZ (d : ℕ) : ℤ :=")
A(f"  ({vec(CHI)} : Fin 23 → ℤ) ⟨d % 23, Nat.mod_lt _ (by norm_num)⟩\n")
A("/-- `Σ_{d ∣ m} χ(d)`. -/")
A("def divZ (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chiZ d\n")
A("/-- The coefficients of `E_t = 2E₁^(1,χ)(tτ)`. -/")
A("def eZ (t n : ℕ) : ℤ := if n = 0 then 3 else if t ∣ n then 2 * divZ (n / t) else 0\n")
A(pj("jW1", W1, "`W₁ = η(τ)η(23τ)`."))
A(pj("jW3", W3, "`W₃ = η(3τ)η(69τ)`."))
A(check("jW1_check", "etaJet 0", "jW1"))
A(check("jW3_check", "etaJet 1", "jW3"))
A(pj("jE1", E1, "`E₁ = 2E₁^(1,χ)(τ)`."))
A(pj("jE3", E3, "`E₃ = 2E₁^(1,χ)(3τ)`."))
A(check("jE1_check", "eZ 1", "jE1"))
A(check("jE3_check", "eZ 3", "jE3"))
A("/-- Cauchy product of coefficient tables. -/")
A("def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2\n")
PN = ["jW1 jW1", "jW1 jW3", "jW3 jW3", "jW1 jE1", "jW1 jE3", "jW3 jE1"]
for k, (nm, _, _, _) in enumerate(PRODS):
    A(pj(f"jP{k}", jP[k], f"`{nm}`."))
for k in range(6):
    A(check(f"jP{k}_check", f"conv {PN[k]}", f"jP{k}"))
A(f"end {NS}")
(root / "Paper60/OpusBases/X69/ProdData.lean").write_text("\n".join(Lines) + "\n")

# ---- ThetaData.lean
Lines = []
A = Lines.append
A("import Paper60.SectionSeven.Brandt.GramLevel")
A(f"import {NS}.EtaData\n")
A("/-! Generated by certificates/opusbases/x69/forms.py. Two theta series `θ₀, θ₁` of an Eichler")
A("order of level 3 in the quaternion algebra ramified at 23 and ∞ (even quaternary lattices of")
A("determinant `69²` with `69·G⁻¹` even), with representation counts through `q^300` certified by")
A("box enumeration, and an isometry `θ₀ ≅ θ₁` modulo 69 (`IsoCert`). `θ₀` is the orthogonal sum")
A("`x² + xy + 6y² ⊥ 3(2z² − zw + 3w²)`; `θ₁ − θ₀ = −69a + (a combination of weight-one products)`. -/\n")
A(f"namespace {NS}")
A("open Paper60.SectionSeven.Residual Paper60.SectionSeven.Brandt")
A("open scoped Matrix\n")
Lines += HEADER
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
U, Vm, Yc, Ea, Eb = iso
A(f"/-- `θ₀ ≅ θ₁` modulo {N}. -/")
A(f"def iso1 : IsoCert th0.G th1.G {N} where")
A(f"  U := {imat(U.rows())}")
A(f"  V := {imat(Vm.rows())}")
A(f"  Y := {imat(Yc.rows())}")
A(f"  E₁ := {imat(Ea.rows())}")
A(f"  E₂ := {imat(Eb.rows())}")
A("  quad := by decide +kernel")
A("  inv₁ := by decide +kernel")
A("  inv₂ := by decide +kernel\n")
A(pj("jD", jD, "The coefficients of `θ₁ − θ₀`."))
A(check("jD_check", "countDiffL th1 th0", "jD"))
A(f"end {NS}")
(root / "Paper60/OpusBases/X69/ThetaData.lean").write_text("\n".join(Lines) + "\n")

# ---- Data.lean
Lines = []
A = Lines.append
A(f"import {NS}.ProdData")
A(f"import {NS}.ThetaData\n")
A("/-! Generated by certificates/opusbases/x69/forms.py. The table `jb` of the base forms")
A("`b = (W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁, θ₁ − θ₀)` of `S₂(Γ₀(69))` through `q^300`, and the")
A("coordinates `y₀ = 69a`, `y₁, …, y₆` (echelon basis `q^j + O(q⁷)` of the span of the six products)")
A("with `YD_j y_j = Σᵢ YC_ji bᵢ`. -/\n")
A(f"namespace {NS}")
A("open Paper60.SectionSeven.Residual\n")
Lines += HEADER
A("/-- **The coefficient table of the base forms** `W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁, θ₁ − θ₀`")
A(f"(valid for `n ≤ {T}`, `X69.tab_base`). -/")
A(f"def jb : Fin {G_DIM} → ℕ → ℤ := ![jP0, jP1, jP2, jP3, jP4, jP5, jD]\n")
A("/-- `YD j · y_j = Σᵢ YC j i · bᵢ`: `y₀ = 69a`, `y_j = q^j + O(q⁷)` for `j ≥ 1`. -/")
A(f"def YC : Fin {G_DIM} → Fin {G_DIM} → ℤ := {mat(YC)}\n")
A(f"def YD : Fin {G_DIM} → ℤ := {vec(YD)}\n")
for j in range(G_DIM):
    A(pj(f"jy{j}", ys[j]))
A(f"def jy : Fin {G_DIM} → ℕ → ℤ := ![" + ", ".join(f"jy{j}" for j in range(G_DIM)) + "]\n")
for j in range(G_DIM):
    A(check(f"y{j}_check", f"(fun n ↦ ∑ i, YC {j} i * jb i n)", f"(fun n ↦ YD {j} * jy {j} n)",
            private=True))
A(f"theorem y_check (j : Fin {G_DIM}) (n : ℕ) (hn : n < {L1}) : ∑ i, YC j i * jb i n = YD j * jy j n := by")
A("  fin_cases j")
for j in range(G_DIM):
    A(f"  · exact y{j}_check n hn")
A("")
A(f"end {NS}")
(root / "Paper60/OpusBases/X69/Data.lean").write_text("\n".join(Lines) + "\n")


# ---------------------------------------------------------------- RankData.lean
def certificate(rows, start, S):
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


baseS, baseInv, baseD = certificate(jb, 1, L1)
ySa, yInv, yD = certificate(ys, 1, L1)
Lines = []
A = Lines.append
A(f"import {NS}.Data\n")
A("/-! Generated by certificates/opusbases/x69/forms.py. Sample coefficients and integral inverses")
A("for the seven base forms `bᵢ` and the seven coordinates `y_j`. -/")
A(f"namespace {NS}\n")
A(f"def baseSample : Fin {G_DIM} → ℕ := {vec(baseS)}")
A(f"def baseInv : Fin {G_DIM} → Fin {G_DIM} → ℤ := {mat(baseInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem baseCheck : ∀ i j, ∑ k, jb i (baseSample k) * baseInv k j =")
A(f"    if i = j then {baseD} else 0 := by")
A("  decide +kernel\n")
A(f"def ySample : Fin {G_DIM} → ℕ := {vec(ySa)}")
A(f"def yInv : Fin {G_DIM} → Fin {G_DIM} → ℤ := {mat(yInv)}\n")
A("set_option maxHeartbeats 0 in")
A("set_option maxRecDepth 8000 in")
A("theorem yCheck : ∀ i j, ∑ k, jy i (ySample k) * yInv k j =")
A(f"    if i = j then {yD} else 0 := by")
A("  decide +kernel\n")
A(f"theorem baseSample_lt : ∀ k, baseSample k < {L1} := by decide")
A(f"theorem ySample_lt : ∀ k, ySample k < {L1} := by decide\n")
A(f"end {NS}")
(root / "Paper60/OpusBases/X69/RankData.lean").write_text("\n".join(Lines) + "\n")

print("boxes:", [[2 * b + 1 for b in g["B"]] for g in grams])
print("YC =", YC, " YD =", YD)
print("samples:", baseS, baseD, ySa, yD)
