"""Table 1, row 12 (X_Δ(36), Δ = ⟨−1, 17, 19⟩ = {1, 17, 19, 35}): forms, model, rank data.

Run from lean/ with `python3 -I -B certificates/opusbases/t1r12/forms.py` (Sage's Python). Writes
Paper60/OpusBases/T1R12/Data.lean, RankData.lean and TorusData.lean. Sage is used only to find
the data; every coefficient is checked in Lean.

S₂(Γ_Δ(36)) = S₂(Γ₀(36)) ⊕ S₂(36, ψ) ⊕ S₂(36, ψ̄) (dimensions 1, 3, 3), ψ the cubic character
mod 9 with ψ(2) = ω = e^{2πi/3}. All characters below take values in the sixth roots of unity
ζᵉ, ζ = 1 + ω = e^{πi/3}; a character is recorded by its exponent function e (`T1R12.Char`).
The five weight-one series (normalized as in Tau Ceti's `normalizedCharE1MF`, level 36):

  A₁ = 72·E₁^{1, χ₋₄ψ},  A₂ = 72·E₁^{1, χ₋₄ψ̄},  B = E₁^{χ₋₃, χ₁₂},  C₁ = E₁^{χ₋₄, ψ},
  C₂ = E₁^{χ₋₄, ψ̄}

have coefficients in ℤ[ω], recorded as pairs (a, b) ↦ a + bω. The seven products

  P₀ = A₁C₂ (trivial character), P₁ = A₁B, P₂ = A₂C₂, P₃ = BC₁ (character ψ),
  P₄ = A₂B, P₅ = A₁C₁, P₆ = BC₂ (character ψ̄)

are cusp forms: at every cusp one of the two factors has constant term zero (Tau Ceti's
`constantTermAt_charE1MF`). The toric coordinates of the sextic del Pezzo surface through the
canonical curve (`explore.sage`) are character-pure, and normalized to start with q they are

  z₀ = (1+ω)/72·P₀,  z₁ = −ω/72·P₄ − ω·P₆,  z₂ = −ω/72·P₂,  z₃ = −ω/72·P₄ + (1+ω)·P₆,
  z₄ = (1+ω)/72·P₁ + (1+ω)·P₃,  z₅ = (1+ω)/72·P₅,  z₆ = (1+ω)/72·P₁ − ω·P₃,

with weights (0,0), (1,0), (1,1), (0,1), (−1,0), (−1,−1), (0,−1) (the order of `DP6`). They satisfy
the nine binomials of `DP6` and the curve quadric

  C = z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁,

checked below the weight-four Sturm length 73 on Γ_Δ(36) (index 216).
"""
from math import gcd
from pathlib import Path

from sage.all import (QQ, ZZ, CyclotomicField, CuspForms, GammaH, PolynomialRing, matrix, vector,
                      divisors, lcm)

root = Path.cwd()
assert (root / "Paper60").is_dir(), "run from lean/"
NS = "Paper60.OpusBases.T1R12"
OUT = root / "Paper60/OpusBases/T1R12"
INDEX = 216
S4 = 4 * INDEX // 12 + 1          # Sturm length in weight four
assert S4 == 73
PREC = S4

K = CyclotomicField(3, 'w')
w = K.gen()
z6 = 1 + w
assert z6 ** 6 == 1 and z6 ** 2 == w


def toZ(c):
    """c ∈ ℤ[ω] as (a, b) with c = a + bω."""
    a, b = K(c).list()
    assert a in ZZ and b in ZZ, c
    return (int(a), int(b))


def fromZ(p):
    return p[0] + p[1] * w


# ---------------------------------------------------------------- characters (as in `Char`)
DL9 = {1: 0, 2: 1, 4: 2, 8: 3, 7: 4, 5: 5}    # discrete logarithm to base 2 modulo 9


def e1(r):
    return 0


def e3(r):
    return 3 if r % 3 == 2 else 0


def e4(r):
    return 3 if r % 4 == 3 else 0


def e12(r):
    return 3 if r % 12 in (5, 7) else 0


def e9a(r):
    return 2 * DL9.get(r % 9, 0) % 6


def e9b(r):
    return 4 * DL9.get(r % 9, 0) % 6


def e36a(r):
    return (e4(r) + e9a(r)) % 6


def e36b(r):
    return (e4(r) + e9b(r)) % 6


CH = {'one': (1, e1), 'm3': (3, e3), 'm4': (4, e4), 'c12': (12, e12), 'psi': (9, e9a),
      'psib': (9, e9b), 'a36': (36, e36a), 'b36': (36, e36b)}


def chv(name, n):
    m, e = CH[name]
    if gcd(n, m) != 1:
        return K(0)
    return z6 ** e(n % m)


for name, (m, e) in CH.items():
    for a in range(m):
        for b in range(m):
            assert chv(name, a * b) == chv(name, a) * chv(name, b)
assert chv('psi', 2) == w and chv('psi', 19) == 1 and chv('psi', 17) == 1
assert all(chv('a36', d) == chv('m4', d) * chv('psi', d) for d in range(36))
assert all(chv('b36', d) == chv('m4', d) * chv('psib', d) for d in range(36))
assert all(chv('c12', d) == chv('m3', d) * chv('m4', d) for d in range(12))

# ---------------------------------------------------------------- the five weight-one series
SER = [('one', 'a36', 72), ('one', 'b36', 72), ('m3', 'c12', 1), ('m4', 'psi', 1),
       ('m4', 'psib', 1)]
for al, be, sc in SER:
    ua, vb = CH[al][0], CH[be][0]
    assert ua * vb == 36
    assert chv(al, ua - 1) * chv(be, vb - 1) == -1          # opposite parity


def c0(k):
    """The constant coefficient: sc · (−B_{1,β}/2) for u = 1 (sc = 72 = 2·36), else 0."""
    al, be, sc = SER[k]
    if CH[al][0] != 1:
        return K(0)
    m = CH[be][0]
    assert sc == 2 * m
    return -sum(a * chv(be, a) for a in range(m))


def tabE(k, n):
    al, be, sc = SER[k]
    if n == 0:
        return c0(k)
    return sc * sum(chv(al, n // d) * chv(be, d) for d in divisors(n))


R = PolynomialRing(K, 'q')
le = [[toZ(tabE(k, n)) for n in range(PREC)] for k in range(5)]


def conv(a, b):
    return [sum(fromZ(a[j]) * fromZ(b[n - j]) for j in range(n + 1)) for n in range(PREC)]


# ---------------------------------------------------------------- cuspidality of the products
def vanish(k, c):
    """Both terms of `constantTermAt_charE1MF` vanish at a cusp with lower-left entry c."""
    al, be, sc = SER[k]
    u, v = CH[al][0], CH[be][0]
    t1 = c % v == 0 and gcd(c // v, u) == 1
    t2 = c % u == 0 and gcd(c // u, v) == 1
    return not t1 and not t2


PA = [0, 0, 1, 2, 1, 0, 2]
PB = [4, 2, 4, 3, 2, 3, 4]
CUSPS = [0] + [2 ** a * 3 ** b for a in range(7) for b in range(7)]
for a, b in zip(PA, PB):
    assert all(vanish(a, c) or vanish(b, c) for c in CUSPS)
lp = [[toZ(x) for x in conv(le[a], le[b])] for a, b in zip(PA, PB)]

# ---------------------------------------------------------------- the toric coordinates
CDEN = 72
CNUM = [{0: (1, 1)}, {4: (0, -1), 6: (0, -72)}, {2: (0, -1)}, {4: (0, -1), 6: (72, 72)},
        {1: (1, 1), 3: (72, 72)}, {5: (1, 1)}, {1: (1, 1), 3: (0, -72)}]
cnum = [[CNUM[i].get(k, (0, 0)) for k in range(7)] for i in range(7)]
jz = []
for i in range(7):
    row = []
    for n in range(PREC):
        s = sum(fromZ(cnum[i][k]) * fromZ(lp[k][n]) for k in range(7))
        assert (s / CDEN) in K
        row.append(toZ(s / CDEN))
    jz.append(row)
for i in range(7):
    assert jz[i][0] == (0, 0) and jz[i][1] == (1, 0)

# the forms span S₂(Γ_Δ(36)) (a sanity check against Sage; Lean proves cuspidality directly)
B2 = CuspForms(GammaH(36, [17, 19, 35]), 2).q_expansion_basis(PREC)
assert len(B2) == 7
MB = matrix(K, [[K(f[n]) for n in range(PREC)] for f in B2])
MZ = matrix(K, [[fromZ(x) for x in row] for row in jz])
assert MZ.rank() == 7 and (MB.stack(MZ)).rank() == 7

jq = {(a, b): [toZ(x) for x in conv(jz[a], jz[b])] for a in range(7) for b in range(7)}
BINOM = [((1, 4), (0, 0)), ((2, 5), (0, 0)), ((3, 6), (0, 0)), ((1, 3), (0, 2)), ((2, 4), (0, 3)),
         ((3, 5), (0, 4)), ((4, 6), (0, 5)), ((1, 5), (0, 6)), ((2, 6), (0, 1))]
for (p, r) in BINOM:
    assert jq[p] == jq[r]
CURVE = [((1, 2), (1, 0)), ((2, 3), (0, 1)), ((3, 4), (0, 1)), ((4, 5), (1, 0)),
         ((5, 6), (-1, -1)), ((6, 1), (-1, -1))]
for n in range(PREC):
    assert sum(fromZ(c) * fromZ(jq[p][n]) for p, c in CURVE) == 0

# ---------------------------------------------------------------- independence samples
PAIRS = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 6), (2, 2), (2, 3),
         (3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)]


def samples(rows, start):
    """Greedy sample indices making the sample matrix invertible, its scaled inverse over ℤ[ω]."""
    idx, cols = [], []
    for n in range(start, PREC):
        cand = cols + [[fromZ(r[n]) for r in rows]]
        if matrix(K, cand).rank() > len(cols):
            idx.append(n)
            cols = cand
        if len(idx) == len(rows):
            break
    V = matrix(K, [[fromZ(r[n]) for n in idx] for r in rows])
    Vi = V.inverse()
    D = lcm([QQ(c).denominator() for x in Vi.list() for c in K(x).list()])
    W = D * Vi
    assert V * W == D * matrix.identity(K, len(rows))
    return idx, [[toZ(x) for x in row] for row in V.rows()], [[toZ(x) for x in row] for row in W.rows()], int(D)


secIdx, secVal, secInv, secD = samples(jz, 1)
prodRows = [jq[p] for p in PAIRS]
prodIdx, prodVal, prodInv, prodD = samples(prodRows, 2)

# ---------------------------------------------------------------- the torus certificate
P2 = PolynomialRing(K, 's,t', order='degrevlex')
s, t = P2.gens()
CE = [K(1), w, w, K(1), w ** 2, w ** 2]
ME = [(2, 1), (1, 2), (-1, 1), (-2, -1), (-1, -2), (1, -1)]


def lau(f):
    return sum(f(i) * CE[i] * s ** (ME[i][0] + 2) * t ** (ME[i][1] + 2) for i in range(6))


H0 = 2 * lau(lambda i: 1)
H1 = lau(lambda i: ME[i][0])
H2 = lau(lambda i: ME[i][1])
I = P2.ideal([H0, H1, H2])
assert t in I
cof = t.lift(I)
TD = lcm([QQ(c).denominator() for f in cof for x in f.coefficients() for c in K(x).list()])
cof = [TD * f for f in cof]
assert TD * t == sum(f * h for f, h in zip(cof, [H0, H1, H2]))
# the same identity over ℤ[W] modulo W² + W + 1: quotient for `linear_combination`
QW = PolynomialRing(QQ, 'W,s,t')
Wv, sv, tv = QW.gens()


def lift(f):
    out = QW(0)
    for c, m in zip(f.coefficients(), f.monomials()):
        a, b = K(c).list()
        out += (a + b * Wv) * sv ** m.degree(s) * tv ** m.degree(t)
    return out


diff = TD * tv - sum(lift(f) * lift(h) for f, h in zip(cof, [H0, H1, H2]))
quo, rem = diff.quo_rem(Wv ** 2 + Wv + 1)
assert rem == 0

# ---------------------------------------------------------------- Lean output helpers


def pr(p):
    return "(%d, %d)" % p


def wlist(name, xs):
    return f"def {name} : List (ℤ × ℤ) :=\n  [{', '.join(pr(p) for p in xs)}]\n"


def wmat(Mx):
    return "![" + ", ".join("![" + ", ".join(pr(p) for p in row) + "]" for row in Mx) + "]"


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def cstr(c):
    """An element of ℤ[ω] as a Lean term in `ω`, and whether it is a negative integer."""
    a, b = K(c).list()
    a, b = QQ(a), QQ(b)
    assert a.denominator() == 1 and b.denominator() == 1
    a, b = int(a), int(b)
    if b == 0:
        return str(abs(a)), a < 0
    bs = "ω" if abs(b) == 1 else "%d * ω" % abs(b)
    if a == 0:
        return (bs if b > 0 else "(-%s)" % bs), False
    return "(%d %s %s)" % (a, "+" if b > 0 else "-", bs), False


def poly(f, var):
    """A polynomial in s, t over ℤ[ω] as a Lean expression."""
    out = ""
    for c, m in sorted(zip(f.coefficients(), f.monomials()),
                       key=lambda x: (-x[1].degree(), -x[1].degree(var[0]))):
        ds_, dt_ = m.degree(var[0]), m.degree(var[1])
        mon = []
        if ds_:
            mon.append("s" if ds_ == 1 else "s ^ %d" % ds_)
        if dt_:
            mon.append("t" if dt_ == 1 else "t ^ %d" % dt_)
        cs, neg = cstr(c)
        term = " * ".join(([] if (cs == "1" and mon) else [cs]) + mon)
        if not out:
            out = ("-" + term) if neg else term
        else:
            out += (" - " if neg else " + ") + term
    return out if out else "0"


def qpoly(f):
    """An integral polynomial in W, s, t with W ↦ ω, as a Lean expression."""
    out = ""
    for c, m in sorted(zip(f.coefficients(), f.monomials()), key=lambda x: str(x[1])):
        assert QQ(c).denominator() == 1
        c = int(c)
        mon = []
        for v, nm in ((Wv, "ω"), (sv, "s"), (tv, "t")):
            d = m.degree(v)
            if d:
                mon.append(nm if d == 1 else "%s ^ %d" % (nm, d))
        term = " * ".join(([] if (abs(c) == 1 and mon) else [str(abs(c))]) + mon)
        if not out:
            out = ("-" + term) if c < 0 else term
        else:
            out += (" - " if c < 0 else " + ") + term
    return out if out else "0"


# ---------------------------------------------------------------- Data.lean
L = []
A = L.append
A(f"import {NS}.Char")
A("")
A("/-! Generated by certificates/opusbases/t1r12/forms.py. Coefficient tables below the weight-four")
A("Sturm length 73 on `Γ_Δ(36)` (index 216), in `ℤ[ω]` (pairs `(a, b) ↦ a + bω`): the five weight-one")
A("series `S k` of `T1R12.Char` (`le`), the seven products `P_k = S (pa k) · S (pb k)` (`lp`), the")
A("toric coordinates `zᵢ` with `72 zᵢ = Σₖ cnum_ik P_k` (`lz`), and kernel checks of every table, of")
A("the nine binomials and of the curve quadric. -/")
A("")
A(f"namespace {NS}")
A("open Paper60.L21 (wmul)")
A("")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000")
A("")
A("/-- The `n`-th entry of a table, zero beyond its end. -/")
A("def gdw (l : List (ℤ × ℤ)) (n : ℕ) : ℤ × ℤ := l.getD n 0")
A("")
A("/-- The Cauchy product of two tables in `ℤ[ω]`. -/")
A("def wconv (a b : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=")
A("  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, wmul (a p.1) (b p.2)")
A("")
for k in range(5):
    A(wlist(f"le{k}", le[k]))
A("def le : Fin 5 → List (ℤ × ℤ) := ![le0, le1, le2, le3, le4]")
A("")
A("theorem chk_e : ∀ (k : Fin 5), ∀ n < 73, tabE k n = gdw (le k) n := by")
A("  decide +kernel")
A("")
A(f"def pa : Fin 7 → Fin 5 := {vec(PA)}")
A(f"def pb : Fin 7 → Fin 5 := {vec(PB)}")
A("")
for k in range(7):
    A(wlist(f"lp{k}", lp[k]))
A("def lp : Fin 7 → List (ℤ × ℤ) := ![lp0, lp1, lp2, lp3, lp4, lp5, lp6]")
A("")
A("theorem chk_p : ∀ (k : Fin 7), ∀ n < 73,")
A("    wconv (gdw (le (pa k))) (gdw (le (pb k))) n = gdw (lp k) n := by")
A("  decide +kernel")
A("")
A("/-- `72 zᵢ = Σₖ cnum_ik P_k`. -/")
A(f"def cnum : Fin 7 → Fin 7 → ℤ × ℤ :=\n  {wmat(cnum)}")
A("")
for i in range(7):
    A(wlist(f"lz{i}", jz[i]))
A("def lz : Fin 7 → List (ℤ × ℤ) := ![lz0, lz1, lz2, lz3, lz4, lz5, lz6]")
A("")
A("/-- The coefficients of `zᵢ`. -/")
A("def jz (i : Fin 7) (n : ℕ) : ℤ × ℤ := gdw (lz i) n")
A("")
A("theorem chk_z : ∀ (i : Fin 7), ∀ n < 73,")
A("    ∑ k, wmul (cnum i k) (gdw (lp k) n) = wmul (72, 0) (jz i n) := by")
A("  decide +kernel")
A("")
A("/-- The coefficients of `z_a z_b`. -/")
A("def jq (a b : Fin 7) (n : ℕ) : ℤ × ℤ := wconv (jz a) (jz b) n")
A("")
for l, ((a, b), (c, d)) in enumerate(BINOM):
    A(f"theorem quad_check{l} : ∀ n : Fin 73, jq {a} {b} n = jq {c} {d} n := by")
    A("  decide +kernel")
    A("")
A("/-- The curve quadric `z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁` (`ω² = −1 − ω`). -/")
A("theorem quad_check9 : ∀ n : Fin 73, jq 1 2 n + wmul (0, 1) (jq 2 3 n) + wmul (0, 1) (jq 3 4 n) +")
A("    jq 4 5 n + wmul (-1, -1) (jq 5 6 n) + wmul (-1, -1) (jq 6 1 n) = 0 := by")
A("  decide +kernel")
A("")
A(f"end {NS}")
(OUT / "Data.lean").write_text("\n".join(L) + "\n")

# ---------------------------------------------------------------- RankData.lean
L = []
A = L.append
A(f"import {NS}.Data")
A("")
A("/-! Generated by certificates/opusbases/t1r12/forms.py. Sample coefficients and scaled inverses")
A("over `ℤ[ω]` for the seven coordinates `zᵢ` and the eighteen products `z_a z_b` in `pairs` (all")
A("quadratic monomials except the pivots `z₁z₄, z₂z₅, z₃z₆, z₁z₃, z₂z₄, z₃z₅, z₄z₆, z₁z₅, z₂z₆, z₁z₂`")
A("of the ten quadrics). The kernel checks the sample values and both inverses. -/")
A("")
A(f"namespace {NS}")
A("open Paper60.L21 (wmul)")
A("")
A("set_option maxHeartbeats 0")
A("set_option maxRecDepth 100000")
A("")
A("/-- The eighteen quadratic monomials kept (all but the ten pivots). -/")
A("def pairs : Fin 18 → Fin 7 × Fin 7 :=")
A("  ![" + ", ".join("(%d, %d)" % p for p in PAIRS) + "]")
A("")
A(f"def secSample : Fin 7 → ℕ := {vec(secIdx)}")
A(f"def secInv : Fin 7 → Fin 7 → ℤ × ℤ :=\n  {wmat(secInv)}")
A("")
A("theorem secCheck : ∀ i j, ∑ k, wmul (jz i (secSample k)) (secInv k j) =")
A(f"    if i = j then ({secD}, 0) else 0 := by")
A("  decide +kernel")
A("")
A(f"def prodSample : Fin 18 → ℕ := {vec(prodIdx)}")
A(f"def prodVal : Fin 18 → Fin 18 → ℤ × ℤ :=\n  {wmat(prodVal)}")
A(f"def prodInv : Fin 18 → Fin 18 → ℤ × ℤ :=\n  {wmat(prodInv)}")
A("")
A("theorem prodVal_check : ∀ i k, jq (pairs i).1 (pairs i).2 (prodSample k) = prodVal i k := by")
A("  decide +kernel")
A("")
A("theorem prodCheck : ∀ i j, ∑ k, wmul (prodVal i k) (prodInv k j) =")
A(f"    if i = j then ({prodD}, 0) else 0 := by")
A("  decide +kernel")
A("")
A("theorem secSample_lt : ∀ k, secSample k < 73 := by decide")
A("theorem prodSample_lt : ∀ k, prodSample k < 73 := by decide")
A("")
A(f"end {NS}")
(OUT / "RankData.lean").write_text("\n".join(L) + "\n")

# ---------------------------------------------------------------- TorusData.lean
L = []
A = L.append
A("import Paper60.NextCountsWork.L21Eis")
A("")
A("/-! Generated by certificates/opusbases/t1r12/forms.py. The curve `C` of `X_Δ(36)` on the toric")
A("sextic del Pezzo surface at the torus point `tv(s, t)`: `H0 = s²t² · qf(C, tv)`,")
A("`H1 = s²t² · (D1 tv)·(C tv)`, `H2 = s²t² · (D2 tv)·(C tv)` (coefficients in `ℤ[ω]`), and a")
A(f"polynomial combination of them equal to `{TD} t`. -/")
A("")
A(f"namespace {NS}")
A("open Paper60.L21 (ω ω_sq)")
A("")
for name, h in (("H0", H0), ("H1", H1), ("H2", H2)):
    A(f"/-- `{name}(s, t)`. -/")
    A(f"noncomputable def {name} (s t : ℂ) : ℂ :=\n    {poly(h, (s, t))}")
    A("")
A("/-- **No singular point on the torus.** -/")
A("theorem torus_cert (s t : ℂ) :")
A(f"    {TD} * t =")
A(f"      ({poly(cof[0], (s, t))}) * H0 s t +")
A(f"      ({poly(cof[1], (s, t))}) * H1 s t +")
A(f"      ({poly(cof[2], (s, t))}) * H2 s t := by")
A("  unfold H0 H1 H2")
A("  have hω : ω ^ 2 + ω + 1 = 0 := by rw [ω_sq]; ring")
A("  linear_combination (")
A(f"      {qpoly(quo)}) * hω")
A("")
A(f"end {NS}")
(OUT / "TorusData.lean").write_text("\n".join(L) + "\n")

print("secD", secD, "prodD", prodD, "TD", TD, "secIdx", secIdx, "prodIdx", prodIdx)
print("max |prodInv|", max(max(abs(x) for x in p) for row in prodInv for p in row))
