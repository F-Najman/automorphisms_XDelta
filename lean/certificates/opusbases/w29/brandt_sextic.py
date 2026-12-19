"""Genus-two X₀(p), p = 29, 31, without eta quotients: Lean modules for the full group.

Run from lean/ with `python3 -B certificates/opusbases/w29/brandt_sextic.py p` (Sage's Python;
p = 29 or 31). Sage is used only to find the data; every coefficient is checked in Lean.

S₂(Γ₀(p)) has no basis of eta quotients here, so the weight-two forms are differences of the
Brandt-module theta series θ₀, θ₁, θ₂: the norm forms (Gram matrix of 2·Nrd, LLL-reduced) of
the left orders of the right ideal classes of the maximal order in the quaternion algebra
ramified at p and ∞. With Dⱼ = θⱼ − θ₀ (j = 1, 2) the echelon basis f = q + …, g = q² + … of
S₂(Γ₀(p)) is f = a₁D₁ + a₂D₂, g = b₁D₁ + b₂D₂ (rational aⱼ, bⱼ).

Writes Paper60/OpusBases/W<p>/Data.lean (the three Gram matrices with representation counts
through q^(p+1), certified by box enumeration (`CountedGram`); coefficient tables below the
weight-12 Sturm length p + 2 and kernel checks of the basis, of every product and of the
identity W² = Σ Fᵢ gⁱ f⁶⁻ⁱ, W = f·Dg − g·Df) and Paper60/OpusBases/W<p>/Full.lean (the forms
on Γ₀(p), W through Mathlib's Serre derivative, the weight-12 identity by the Sturm bound, the
model y² = F*(x) for x = f/g, y = W/g³ on the compact curve through the `W2` ratios (no
nonvanishing denominator needed), and `X0Batch.Full p 2 2` through `S<p>.full_of_relation`).

The sextic F (ascending, in x' = g/f, y' = q dx'/dq / f = W/f³) is the one of
`certificates/opusbases/sextics.tsv` and of `S<p>Model.lean`; F* = Σ Fᵢ X⁶⁻ⁱ is `S<p>.sexZ`.
"""
import sys
from fractions import Fraction
from pathlib import Path

from sage.all import (BrandtModule, CuspForms, Gamma0, QQ, ZZ, QuadraticForm, matrix, vector,
                      PowerSeriesRing, lcm)

CONFIG = {
    29: dict(F=[1, -4, -12, 2, 8, 8, -7]),
    31: dict(F=[1, -8, 6, 18, -11, -14, -3]),
}

p = int(sys.argv[1])
F = CONFIG[p]["F"]
S = p + 2              # Sturm length of M₁₂(Γ₀(p)): 12 (p + 1) / 12 + 1
T = S - 1              # counts needed through q^T
PREC = 200             # precision of the (non-certified) Sage check of the identity
NS = f"Paper60.OpusBases.W{p}"
root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"

# ---------------------------------------------------------------- Sage data
B = BrandtModule(p)
ideals = B.right_ideals()
assert len(ideals) == 3


def gram_of(I):
    # I·Ī = N(I)·O_l(I): the trace form of the left order of I
    e = (I * I.conjugate()).basis()
    G = matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / I.norm() ** 2)
    G = matrix(ZZ, G)
    U = G.LLL_gram()
    return U.transpose() * G * U


def counts(G, n):
    th = QuadraticForm(ZZ, G).theta_series(n + 1)   # Q(v) = vᵀ G v / 2
    return [int(c) for c in th.padded_list(n + 1)]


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
for I in ideals:
    G = gram_of(I)
    assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(4)) and G.det() == p ** 2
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
    grams.append(dict(G=G, H=H, U=U, D=D, B=Bv, counts=counts(G, T), long=counts(G, PREC)))

R = PowerSeriesRing(QQ, "q", default_prec=PREC)
q = R.gen()
th = [R(g["long"]).add_bigoh(PREC) for g in grams]
Dl = [th[1] - th[0], th[2] - th[0]]
fS, gS = CuspForms(Gamma0(p), 2).q_expansion_basis(PREC)
assert fS.valuation() == 1 and gS.valuation() == 2
V = matrix(QQ, [d.padded_list(PREC) for d in Dl])
cf = V.solve_left(vector(QQ, fS.padded_list(PREC)))
cg = V.solve_left(vector(QQ, gS.padded_list(PREC)))
fR = cf[0] * Dl[0] + cf[1] * Dl[1]
gR = cg[0] * Dl[0] + cg[1] * Dl[1]
assert fR.padded_list(PREC) == fS.padded_list(PREC)
assert gR.padded_list(PREC) == gS.padded_list(PREC)
WR = fR * q * gR.derivative() - gR * q * fR.derivative()
lhs = WR ** 2
rhs = sum(F[i] * gR ** i * fR ** (6 - i) for i in range(7))
assert (lhs - rhs).add_bigoh(PREC - 10).is_zero(), "the sextic identity fails"


def Z(x):
    return [int(c) for c in x.padded_list(S)]


jf, jg, jW = Z(fR), Z(gR), Z(WR)
assert all(QQ(c).denominator() == 1 for c in fR.padded_list(S) + gR.padded_list(S))


def conv(x, y):
    return [sum(x[k] * y[n - k] for k in range(n + 1)) for n in range(S)]


jDf = [n * jf[n] for n in range(S)]
jDg = [n * jg[n] for n in range(S)]
assert [a - b for a, b in zip(conv(jf, jDg), conv(jg, jDf))] == jW
jW2 = conv(jW, jW)
fp = {1: jf}
gp = {1: jg}
fp[2] = conv(jf, jf); gp[2] = conv(jg, jg)
fp[3] = conv(fp[2], jf); gp[3] = conv(gp[2], jg)
fp[4] = conv(fp[2], fp[2]); gp[4] = conv(gp[2], gp[2])
fp[5] = conv(fp[4], jf); gp[5] = conv(gp[4], jg)
fp[6] = conv(fp[3], fp[3]); gp[6] = conv(gp[3], gp[3])
jm = {0: fp[6], 6: gp[6]}
for i in range(1, 6):
    jm[i] = conv(gp[i], fp[6 - i])
for n in range(S):
    assert jW2[n] - sum(F[i] * jm[i][n] for i in range(7)) == 0
assert jf[1] == 1 and jg[1] == 0 and jg[2] == 1

# rational coefficients of f, g in D₁, D₂ as (numerator, denominator)
dF = int(lcm([QQ(c).denominator() for c in cf]))
dG = int(lcm([QQ(c).denominator() for c in cg]))
nF = [int(c * dF) for c in cf]
nG = [int(c * dG) for c in cg]


# ---------------------------------------------------------------- Lean text
def comb(ns, d):
    """`(n₀·D₁ + n₁·D₂)/d` for docstrings, e.g. `(D₂ − D₁)/4`, `−D₂/2`."""
    terms = [(n, x) for n, x in zip(ns, ["D₁", "D₂"]) if n != 0]
    terms.sort(key=lambda t: t[0] < 0)          # a positive term first, if any
    out = ""
    for k, (n, x) in enumerate(terms):
        a = "" if abs(n) == 1 else f"{abs(n)}·"
        if k == 0:
            out = ("−" if n < 0 else "") + a + x
        else:
            out += (" − " if n < 0 else " + ") + a + x
    if d == 1:
        return out
    return f"({out})/{d}" if len(terms) > 1 else f"{out}/{d}"


def mat(m):
    return "!![" + "; ".join(", ".join(str(x) for x in r) for r in m) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def qs(x):
    f = Fraction(int(QQ(x).numerator()), int(QQ(x).denominator()))
    return str(f.numerator) if f.denominator == 1 else "%d/%d" % (f.numerator, f.denominator)


def qmat(m):
    return "!![" + "; ".join(", ".join(qs(x) for x in r) for r in m) + "]"


def table(name, xs):
    return (f"def {name}Data : Array ℤ := #[{', '.join(str(x) for x in xs)}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n")


out = []
w = out.append
w("import Paper60.SectionSeven.Brandt.Family\n")
w(f"""/-! Generated by certificates/opusbases/w29/brandt_sextic.py {p}. The three Brandt-module theta
series `θ₀, θ₁, θ₂` of level {p} (norm forms of the left orders of the right ideal classes of the
maximal order in the quaternion algebra ramified at {p} and ∞), with representation counts
through `q^{T}` certified by box enumeration; coefficient tables below the weight-12 Sturm length
{S} of `f = {comb(nF, dF)}`, `g = {comb(nG, dG)}` (`Dⱼ = θⱼ − θ₀`),
of the Wronskian `W = f·Dg − g·Df` and of the weight-12 products, with kernel checks of the
basis, of every product and of the identity `W² = Σ Fᵢ gⁱ f⁶⁻ⁱ`. -/
""")
w(f"namespace {NS}\n")
w("open Paper60.SectionSeven.Brandt")
w("open scoped Matrix\n")
w("set_option maxHeartbeats 0")
w("set_option maxRecDepth 100000\n")
w(f"instance fact_prime_{p} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩\n")
for j, c in enumerate(grams):
    w(f"/-- The Gram matrix of `θ{'₀₁₂'[j]}`. -/")
    w(f"def th{j} : CountedGram {p} {T} where")
    w(f"  G := {mat(c['G'])}")
    w("  symm := by decide")
    w("  even := by decide")
    w(f"  H := {mat(c['H'])}")
    w("  mul := by decide")
    w("  evenH := by decide")
    w("  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl")
    w(f"  U := {qmat(c['U'])}")
    w(f"  D := ![{', '.join(qs(x) for x in c['D'])}]")
    w("  posD := by intro i; fin_cases i <;> norm_num")
    w("  ldl := by")
    w("    ext i j")
    w("    fin_cases i <;> fin_cases j <;>")
    w("      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num")
    w("  triU := by")
    w("    intro i j h")
    w("    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)")
    w("  diagU := by intro i; fin_cases i <;> rfl")
    w(f"  B := {vec(c['B'])}")
    w(f"  counts := [{', '.join(str(x) for x in c['counts'])}]")
    w("  hB := by decide")
    w("  hcounts := by decide +kernel\n")
w(table("jf", jf))
w(table("jg", jg))
w(table("jW", jW))
w(table("jW2", jW2))
for i in range(2, 7):
    w(table(f"jf{i}", fp[i]))
for i in range(2, 7):
    w(table(f"jg{i}", gp[i]))
for i in range(7):
    w(table(f"jm{i}", jm[i]))
w("""/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2
""")
w("def jDf (n : ℕ) : ℤ := n * jf n")
w("def jDg (n : ℕ) : ℤ := n * jg n\n")
w(f"theorem basis_check : ∀ n : Fin {S},")
w(f"    {dF} * jf n = ({nF[0]}) * countDiff th1 th0 n + ({nF[1]}) * countDiff th2 th0 n ∧")
w(f"    {dG} * jg n = ({nG[0]}) * countDiff th1 th0 n + ({nG[1]}) * countDiff th2 th0 n := by")
w("  decide +kernel\n")
w(f"theorem W_check : ∀ n : Fin {S}, conv jf jDg n - conv jg jDf n = jW n ∧ conv jW jW n = jW2 n := by")
w("  decide +kernel\n")
pc = ["conv jf jf n = jf2 n", "conv jg jg n = jg2 n", "conv jf2 jf n = jf3 n",
      "conv jg2 jg n = jg3 n", "conv jf2 jf2 n = jf4 n", "conv jg2 jg2 n = jg4 n",
      "conv jf4 jf n = jf5 n", "conv jg4 jg n = jg5 n", "conv jf3 jf3 n = jf6 n",
      "conv jg3 jg3 n = jg6 n", "conv jg jf5 n = jm1 n", "conv jg2 jf4 n = jm2 n",
      "conv jg3 jf3 n = jm3 n", "conv jg4 jf2 n = jm4 n", "conv jg5 jf n = jm5 n",
      "jf6 n = jm0 n", "jg6 n = jm6 n"]
w(f"theorem pow_check : ∀ n : Fin {S},")
w("    " + " ∧\n    ".join(pc) + " := by")
w("  decide +kernel\n")
rel = " - ".join(["jW2 n"] + [f"({F[i]}) * jm{i} n" for i in range(7)])
w(f"theorem rel_check : ∀ n : Fin {S}, {rel} = 0 := by")
w("  decide +kernel\n")
w("theorem leading_check : jf 1 = 1 ∧ jg 1 = 0 ∧ jg 2 = 1 := by")
w("  decide +kernel\n")
w(f"end {NS}")
data_text = "\n".join(out) + "\n"

# ---------------------------------------------------------------- Full.lean
def wrap(terms, k, sep):
    """`a + b + …`, breaking the line after every `k` terms."""
    rows = [" + ".join(terms[i:i + k]) for i in range(0, len(terms), k)]
    return (" +" + sep).join(rows)


SUB = {
    "@P@": str(p), "@T@": str(T), "@S@": str(S), "@IDX@": str(p + 1), "@NS@": NS,
    "@dF@": str(dF), "@dG@": str(dG),
    "@nF0@": str(nF[0]), "@nF1@": str(nF[1]), "@nG0@": str(nG[0]), "@nG1@": str(nG[1]),
    "@FCOMB@": comb(nF, dF), "@GCOMB@": comb(nG, dG),
    "@F@": "[" + ", ".join(str(x) for x in F) + "]",
    "@RELFORM@": wrap([f"({F[i]} : ℂ) • t{i}" for i in range(7)], 4, "\n    "),
    "@RELVAL@": wrap([f"({F[i]}) * gF τ ^ {i} * fF τ ^ {6 - i}" for i in range(7)], 2, "\n      "),
}
template = (Path(__file__).resolve().parent / "Full.lean.in").read_text()
full_text = template
for k, v in SUB.items():
    full_text = full_text.replace(k, v)
assert "@" not in full_text.replace("@[", "")

outdir = root / "Paper60" / "OpusBases" / f"W{p}"
outdir.mkdir(parents=True, exist_ok=True)
(outdir / "Data.lean").write_text(data_text)
(outdir / "Full.lean").write_text(full_text)
print(f"p={p} S={S} boxes={[(2 * b + 1) for g in grams for b in g['B']]} "
      f"f=({nF[0]}*D1+{nF[1]}*D2)/{dF} g=({nG[0]}*D1+{nG[1]}*D2)/{dG}")
