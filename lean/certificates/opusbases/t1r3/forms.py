"""Table 1, row 3 (X_Δ(25), Δ = {1, 7, 18, 24}): forms, model, rank data, reductions.

Run from lean/ with `python3 -I -B certificates/opusbases/t1r3/forms.py` (Sage's Python). Writes
Paper60/OpusBases/T1R3/Data.lean, RankData.lean and TensorData.lean. Sage is used only to find the
data; every coefficient is checked in Lean.

S₂(Γ_Δ(25)) = ⊕_χ S₂(25, χ) over the four characters χ of order five mod 25 (each of dimension
one; S₂(Γ₀(25)) = 0). With ψ the character mod 25 of order 20, ψ(2) = ζ = e^{2πi/20}, and ε the
character mod 5 of order 4, ε(2) = i = ζ⁵ (`T1R3.Char`), the weight-one series
E_j = 50·E₁^{1,ψʲ} (j ∈ {1, 3, 7, 9}) and A_a = E₁^{εᵃ,ε²} (a ∈ {1, 3}) have coefficients in
ℤ[ζ] = ℤ[ζ₅][i], recorded as pairs of quadruples ((a₀, a₁, a₂, a₃), (b₀, b₁, b₂, b₃)) ↦
Σ aₖζ₅ᵏ + (Σ bₖζ₅ᵏ)i, where ζ₅ = ζ⁴ and ζ = iζ₅⁴. The four products P_k = E_{j_k} A_{a_k} with
(j, a) = (1, 1), (3, 3), (7, 3), (9, 1) have the characters ψ¹⁶, ψ⁸, ψ¹², ψ⁴ (4 ∣ j + 5a + 10),
trivial on Δ, and are cusp forms (constant terms, `T1R3.Cusp`); each is a nonzero multiple of
the newform of its character. The coordinates x₀, …, x₃ are Sage's echelon basis of
S₂(Γ_H(25)), H = ⟨7⟩, as ℚ(ζ)-combinations of the P_k.

The canonical model (checked below the Sturm lengths 51 and 76 on Γ_Δ(25), index 150):
Q = x₁² − x₀x₂ − x₁x₃ + 2x₂x₃ − x₃², and a cubic C (the smallest representative modulo x_a·Q).
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm, gcd as mgcd
from pathlib import Path

from sage.all import (QQ, ZZ, CyclotomicField, CuspForms, GammaH, DirichletGroup, PowerSeriesRing,
                      PolynomialRing, matrix, vector, divisors)

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"

NS = "Paper60.OpusBases.T1R3"
INDEX = 150
S = 6 * INDEX // 12 + 1          # Sturm length in weight 6 (76)
S4 = 4 * INDEX // 12 + 1         # Sturm length in weight 4 (51)
assert (S, S4) == (76, 51)
PREC = 120

# ---------------------------------------------------------------- ℤ[ζ] = ℤ[ζ₅][i]
K = CyclotomicField(20, 'z')
zg = K.gen()
Z5g = zg**4
Ig = zg**5
assert zg == Ig * Z5g**4
BAS = [Z5g**k for k in range(4)] + [Z5g**k * Ig for k in range(4)]
BM = matrix(QQ, [b.list() for b in BAS])


def toZ(c):
    """c ∈ ℤ[ζ] as ((a0, a1, a2, a3), (b0, b1, b2, b3))."""
    v = BM.solve_left(vector(QQ, K(c).list()))
    assert all(x in ZZ for x in v)
    v = [int(x) for x in v]
    return (tuple(v[:4]), tuple(v[4:]))


def fromZ(p):
    return sum(p[0][k] * BAS[k] for k in range(4)) + sum(p[1][k] * BAS[4 + k] for k in range(4))


R = PowerSeriesRing(K, 'q', default_prec=PREC)
DL25 = [0] * 25
for k in range(20):
    DL25[pow(2, k, 25)] = k
DL5 = [0] * 5
for k in range(4):
    DL5[pow(2, k, 5)] = k


def psi(j, d):
    d %= 25
    return K(0) if d % 5 == 0 else zg ** ((j * DL25[d]) % 20)


def eps(a, d):
    d %= 5
    return K(0) if d == 0 else zg ** ((a * 5 * DL5[d]) % 20)


def tabE(j, n):
    if n == 0:
        return -sum(k * psi(j, k) for k in range(25))
    return 50 * sum(psi(j, d) for d in divisors(n))


def tabA(a, n):
    if n == 0:
        return K(0)
    return sum(eps(a, n // d) * eps(2, d) for d in divisors(n))


EJ = [1, 3, 7, 9]
AA = [1, 3]
PA = [0, 1, 1, 0]                 # P_k = E_{EJ[k]} · A_{AA[PA[k]]}
for k, j in enumerate(EJ):
    assert (j + 5 * AA[PA[k]] + 10) % 4 == 0
Ek = [[K(tabE(j, n)) for n in range(PREC)] for j in EJ]
Ak = [[K(tabA(a, n)) for n in range(PREC)] for a in AA]
D25 = DirichletGroup(25, K)
psD = [c for c in D25 if c(2) == zg][0]
for k, j in enumerate(EJ):
    B1 = sum(t * (psD ** j)(t) for t in range(25)) / 25
    assert Ek[k][0] == -25 * B1
Es = [R(e, PREC) for e in Ek]
As = [R(a, PREC) for a in Ak]
Pser = [Es[k] * As[PA[k]] for k in range(4)]
lp = [[toZ(c) for c in P.padded_list(S)] for P in Pser]
# each product is a multiple of the newform of its character
for k, j in enumerate(EJ):
    ch = (j + 5 * AA[PA[k]] + 10) % 20
    f = CuspForms(psD ** ch, 2).q_expansion_basis(PREC)[0]
    fl = R([K(c) for c in f.padded_list(PREC)], PREC)
    assert Pser[k] == Pser[k][1] * fl and Pser[k][1] != 0

# ---------------------------------------------------------------- the coordinates
SB = CuspForms(GammaH(25, [7]), 2).q_expansion_basis(PREC)
X = [R([K(c) for c in f.padded_list(PREC)], PREC) for f in SB]
assert all(c in ZZ for f in X for c in f.padded_list(PREC))
xs = [[int(c) for c in f.padded_list(S)] for f in X]
Mp = matrix(K, [[Pser[k][n] for n in range(1, 9)] for k in range(4)])
cnum, cden = [], []
for i in range(4):
    sol = Mp.solve_left(vector(K, [X[i][n] for n in range(1, 9)]))
    assert sum(sol[k] * Pser[k] for k in range(4)) == X[i]
    den = lcm(*[int(QQ(c).denominator()) for z_ in sol for c in K(z_).list()])
    cden.append(den)
    cnum.append([toZ(den * z_) for z_ in sol])
    assert sum(fromZ(cnum[i][k]) * Pser[k] for k in range(4)) == den * X[i]

# ---------------------------------------------------------------- the canonical model
Rx = PolynomialRing(QQ, "x0,x1,x2,x3")
Xg = Rx.gens()
Qp = Xg[1]**2 - Xg[0]*Xg[2] - Xg[1]*Xg[3] + 2*Xg[2]*Xg[3] - Xg[3]**2
C0 = (Xg[1]**3 - Xg[0]*Xg[2]**2 - Xg[0]**2*Xg[3] + 2*Xg[1]*Xg[2]*Xg[3] + Xg[2]**2*Xg[3]
      + Xg[0]*Xg[3]**2 - 3*Xg[1]*Xg[3]**2 + Xg[2]*Xg[3]**2 - Xg[3]**3)
assert (Qp(*X)).add_bigoh(PREC - 5) == 0 and (C0(*X)).add_bigoh(PREC - 5) == 0
bestC = None
for ls in product(range(-2, 3), repeat=4):
    Cn = C0 + sum(l * Xg[a] * Qp for a, l in enumerate(ls))
    key = (max(abs(c) for c in Cn.coefficients()), len(Cn.coefficients()), ls)
    if bestC is None or key < bestC[0]:
        bestC = (key, Cn)
Cp = bestC[1]
assert (Cp(*X)).add_bigoh(PREC - 5) == 0
mons2 = [(a, b) for a in range(4) for b in range(a, 4)]
mons3 = [(a, b, c) for a in range(4) for b in range(a, 4) for c in range(b, 4)]


def mon(t):
    m = Rx(1)
    for i in t:
        m *= Xg[i]
    return m


def coeff(f, t):
    return f.monomial_coefficient(mon(t))


QUAD = [(int(coeff(Qp, t)), t) for t in mons2 if coeff(Qp, t) != 0]
CUB = [(int(coeff(Cp, t)), t) for t in mons3 if coeff(Cp, t) != 0]


def conv(a, b):
    return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(S)]


jq = {(a, b): conv(xs[a], xs[b]) for a in range(4) for b in range(a, 4)}


def q2(a, b):
    return jq[(min(a, b), max(a, b))]


def cube(a, b, c):
    return conv(q2(a, b), xs[c])


for n in range(S):
    assert sum(c * q2(*t)[n] for c, t in QUAD) == 0
    assert sum(c * cube(*t)[n] for c, t in CUB) == 0

# ---------------------------------------------------------------- pivots, pairs, triples
rels = [Xg[a] * Qp for a in range(4)] + [Cp]
QPIV = [t for c, t in QUAD if c == 1][0]
best = None
for Sx in combinations(range(20), 5):
    Mx = matrix(ZZ, [[coeff(f, mons3[i]) for f in rels] for i in Sx])
    d = abs(Mx.det())
    if d:
        key = (d, max(abs(c) for c in (d * Mx.inverse()).list()))
        if best is None or key < best[0]:
            best = (key, Sx)
DC = int(best[0][0])
PIV3 = [mons3[i] for i in best[1]]
PAIRS = [t for t in mons2 if t != QPIV]
TRIPLES = [t for t in mons3 if t not in PIV3]
assert len(PAIRS) == 9 and len(TRIPLES) == 15

# ---------------------------------------------------------------- Lean helpers
SUB = "₀₁₂₃"
SUP = {2: "²", 3: "³"}


def monstr(t):
    out = ""
    for i in sorted(set(t)):
        out += "x" + SUB[i] + SUP.get(t.count(i), "")
    return out


def mat(Mx):
    return "![" + ", ".join("![" + ", ".join(str(v) for v in row) + "]" for row in Mx) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def pz(p):
    return "((%d, %d, %d, %d), (%d, %d, %d, %d))" % (p[0] + p[1])


def zlist(name, xs_):
    return f"def {name} : List Z20 :=\n  [{', '.join(pz(p) for p in xs_)}]\n"


def arr(name, v):
    return (f"def {name}Data : Array ℤ := #[{', '.join(map(str, v))}]\n"
            f"def {name} (n : ℕ) : ℤ := {name}Data[n]?.getD 0\n")


def lin_int(terms):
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
A(f"import {NS}.Char\n")
A("/-! Generated by certificates/opusbases/t1r3/forms.py. Coefficient tables below the weight-six")
A(f"Sturm length {S} on `Γ_Δ(25)` (index {INDEX}): the weight-one series `E j = 50·E₁^{{1,ψʲ}}` and")
A("`A a = E₁^{εᵃ,ε²}` (`T1R3.Char`, coefficients in `ℤ[ζ] = ℤ[ζ₅][i]`), the four products")
A("`P_k = E (ej k) · A (aa (pa k))`, the coordinates `x_i` with `cden_i x_i = Σₖ cnum_ik P_k`,")
A("the products `x_a x_b`, `x_a x_b x_c`; kernel checks of every table and of the quadric and the")
A("cubic. -/\n")
A(f"namespace {NS}\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A("/-- Table lookup in `ℤ[ζ]`. -/")
A("def gdz20 (l : List Z20) (n : ℕ) : Z20 := l.getD n 0\n")
A("/-- Cauchy product in `ℤ[ζ]`. -/")
A("def zconv (a b : ℕ → Z20) (n : ℕ) : Z20 :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, mul20 (a p.1) (b p.2)\n")
A("/-- Cauchy product in `ℤ`. -/")
A("def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2\n")
for k, j in enumerate(EJ):
    A(f"/-- `E {j}`. -/")
    A(zlist(f"le{k}", [toZ(c) for c in Ek[k][:S]]))
A("def le : Fin 4 → List Z20 := ![le0, le1, le2, le3]\n")
A(f"def ej : Fin 4 → ℕ := {vec(EJ)}\n")
A(f"theorem chk_e : ∀ (k : Fin 4), ∀ n < {S}, tabE (ej k) n = gdz20 (le k) n := by")
A("  decide +kernel\n")
for k, a in enumerate(AA):
    A(f"/-- `A {a}`. -/")
    A(zlist(f"la{k}", [toZ(c) for c in Ak[k][:S]]))
A("def la : Fin 2 → List Z20 := ![la0, la1]\n")
A(f"def aa : Fin 2 → ℕ := {vec(AA)}\n")
A(f"theorem chk_a : ∀ (k : Fin 2), ∀ n < {S}, tabA (aa k) n = gdz20 (la k) n := by")
A("  decide +kernel\n")
A("/-- The products `P_k = E (ej k) · A (aa (pa k))`. -/")
A(f"def pa : Fin 4 → Fin 2 := {vec(PA)}\n")
for k in range(4):
    A(zlist(f"lp{k}", lp[k]))
A("def lp : Fin 4 → List Z20 := ![lp0, lp1, lp2, lp3]\n")
A(f"theorem chk_p : ∀ (k : Fin 4), ∀ n < {S}, zconv (gdz20 (le k)) (gdz20 (la (pa k))) n =")
A("    gdz20 (lp k) n := by")
A("  decide +kernel\n")
for i in range(4):
    A(arr(f"jx{i}", xs[i]))
A("def jx : Fin 4 → ℕ → ℤ := ![jx0, jx1, jx2, jx3]\n")
A("/-- `cden_i x_i = Σₖ cnum_ik P_k`. -/")
A("def cnum : Fin 4 → Fin 4 → Z20 :=")
A("  ![" + ",\n    ".join("![" + ", ".join(pz(p) for p in cnum[i]) + "]" for i in range(4)) + "]\n")
A(f"def cden : Fin 4 → ℤ := {vec(cden)}\n")
A(f"theorem chk_x : ∀ (i : Fin 4), ∀ n < {S},")
A("    (∑ k, mul20 (cnum i k) (gdz20 (lp k) n)) = ((cden i * jx i n, 0, 0, 0), 0) := by")
A("  decide +kernel\n")
for (a, b) in jq:
    A(arr(f"jq{a}{b}", jq[(a, b)]))
A("/-- The products `x_a x_b`, as a symmetric matrix of tables. -/")
A("def jq : Fin 4 → Fin 4 → ℕ → ℤ :=")
A("  ![" + ", ".join("![" + ", ".join("jq%d%d" % (min(a, b), max(a, b)) for b in range(4)) + "]"
                     for a in range(4)) + "]\n")
A(f"theorem jq_check : ∀ (a b : Fin 4) (n : Fin {S}), conv (jx a) (jx b) n = jq a b n := by")
A("  decide +kernel\n")
A("/-- Coefficient `n` of `x_a x_b x_c`. -/")
A("def cubeJet (a b c : Fin 4) (n : ℕ) : ℤ := conv (jq a b) (jx c) n\n")
A(f"theorem quad_check : ∀ n : Fin {S}, "
  + lin_int([(c, "jq %d %d n" % t) for c, t in QUAD]) + " = 0 := by")
A("  decide +kernel\n")
A(f"theorem cubic_check : ∀ n : Fin {S},")
A("    " + lin_int([(c, "cubeJet %d %d %d n" % t) for c, t in CUB]) + " = 0 := by")
A("  decide +kernel\n")
A(f"end {NS}")
outdir = root / "Paper60/OpusBases/T1R3"
outdir.mkdir(parents=True, exist_ok=True)
(outdir / "Data.lean").write_text("\n".join(L) + "\n")


# ---------------------------------------------------------------- RankData.lean
def certificate(rows, start):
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
A("/-! Generated by certificates/opusbases/t1r3/forms.py. Sample coefficients and integral inverses")
A("for the four forms `x_j`, the nine products `x_a x_b` in `pairs` (all monomials but "
  + f"`{monstr(QPIV)}`) and")
A("the fifteen products `x_a x_b x_c` in `triples` (all cubic monomials but the five pivots")
A(", ".join("`%s`" % monstr(t) for t in PIV3) + f", which carry a minor of determinant `{DC}` of the")
A("relations `X_a·Q` and `C`). The kernel checks the sample values and the three inverses. -/")
A(f"namespace {NS}\n")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000\n")
A(f"/-- The nine quadratic monomials kept (all but `{monstr(QPIV)}`). -/")
A("def pairs : Fin 9 → Fin 4 × Fin 4 :=")
A("  ![" + ", ".join("(%d, %d)" % t for t in PAIRS) + "]\n")
A("/-- The fifteen cubic monomials kept. -/")
A("def triples : Fin 15 → Fin 4 × Fin 4 × Fin 4 :=")
A("  ![" + ", ".join("(%d, %d, %d)" % t for t in TRIPLES) + "]\n")
A(f"def secSample : Fin 4 → ℕ := {vec(secS)}")
A(f"def secInv : Fin 4 → Fin 4 → ℤ := {mat(secInv)}\n")
A("theorem secCheck : ∀ i j, ∑ k, jx i (secSample k) * secInv k j =")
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
(outdir / "RankData.lean").write_text("\n".join(L) + "\n")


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


cq = coeff(Qp, QPIV)
assert cq == 1
qlam_def = tsum(QPIV)
qrho = []
for t in PAIRS:
    c = coeff(Qp, t)
    e = tsum(t)
    if c != 0:
        e += (" - " if c > 0 else " + ") + ("" if abs(c) == 1 else "%s * " % abs(c)) + "qlam q"
    qrho.append(e)
Mp3 = matrix(ZZ, [[coeff(f, t) for f in rels] for t in PIV3])
assert abs(Mp3.det()) == DC
Minv = DC * Mp3.inverse()
assert all(c in ZZ for c in Minv.list())
mult_names = ["cl0 q", "cl1 q", "cl2 q", "cl3 q", "clam q"]
mult_defs = []
for i in range(5):
    parts = [(Minv[i, j], "(" + tsum(t) + ")") for j, t in enumerate(PIV3) if Minv[i, j] != 0]
    mult_defs.append(lin([c for c, _ in parts], [n for _, n in parts]))
crho = []
for t in TRIPLES:
    cs = [-coeff(f, t) for f in rels]
    e = tsum(t) if DC == 1 else "%d * (%s)" % (DC, tsum(t))
    rest = lin(cs, mult_names)
    if rest != "0":
        e += " - " + rest[1:] if rest.startswith("-") else " + " + rest
    crho.append(e)
names = ["q%d%d%d" % t for t in product(range(4), repeat=3)]
Rq = PolynomialRing(QQ, names + ["y0", "y1", "y2", "y3"])
qv = dict(zip(product(range(4), repeat=3), Rq.gens()[:64]))
xx = Rq.gens()[64:]
form = sum(qv[t] * xx[t[0]] * xx[t[1]] * xx[t[2]] for t in qv)
Tp = vector(Rq, [sum(qv[s] for s in sym(t)) for t in PIV3])
mult = Minv.change_ring(Rq) * Tp
rem = DC * form - sum(mult[a] * xx[a] for a in range(4)) * Qp(*xx) - mult[4] * Cp(*xx)
tot = sum((DC * sum(qv[s] for s in sym(t))
           - sum(mult[i] * Rq(coeff(f, t)) for i, f in enumerate(rels)))
          * xx[t[0]] * xx[t[1]] * xx[t[2]] for t in TRIPLES)
assert rem == tot

L = []
A = L.append
A(f"import {NS}.SplitData")
A(f"import {NS}.RankData")
A("")
A("/-! Generated by certificates/opusbases/t1r3/forms.py. Reduction of a quadratic form modulo the")
A(f"canonical quadric `Q` (pivot `{monstr(QPIV)}`) and of `{DC}` times a cubic form modulo `x_a·Q` and")
A("`C` (pivots " + ", ".join("`%s`" % monstr(t) for t in PIV3) + "; the pivot minor has")
A(f"determinant `{DC}`, the smallest possible): the multipliers and the remainders on the monomials of")
A("`pairs` and `triples`. -/")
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
A("def qlam (q : Fin 4 × Fin 4 → B) : B := %s" % qlam_def)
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
A("/-- The scale of the cubic reduction (the smallest determinant of a pivot minor). -/")
A("def cubScale : ℕ := %d" % DC)
A("")
A("theorem cub_decomp (q : Fin 4 × Fin 4 × Fin 4 → B) (x : Fin 4 → B) :")
A("    (cubScale : B) * ∑ p : Fin 4 × Fin 4 × Fin 4, q p * (x p.1 * x p.2.1 * x p.2.2) =")
A("      (cl0 q * x 0 + cl1 q * x 1 + cl2 q * x 2 + cl3 q * x 3) * Qf (x 0) (x 1) (x 2) (x 3) +")
A("        clam q * Cf (x 0) (x 1) (x 2) (x 3) +")
A("      ∑ a : Fin 15, crho q a * (x (triples a).1 * x (triples a).2.1 * x (triples a).2.2) := by")
A("  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]")
A("  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, crho, triples, Matrix.cons_val_succ,")
A("    Matrix.cons_val_zero, cl0, cl1, cl2, cl3, clam, Qf, Cf, cubScale]")
A("  push_cast")
A("  ring")
A("")
A(f"end {NS}")
A("")
(outdir / "TensorData.lean").write_text("\n".join(L))

print("cden:", cden)
print("QUAD =", QUAD, " QPIV =", QPIV)
print("C =", Cp, " PIV3 =", PIV3, " (det, max|D Minv|) =", best[0])
print("secD, prodD, cubD =", secD, prodD, cubD, " samples:", secS, prodS, cubS)
