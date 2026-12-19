"""Table 1, row 3: the split coordinates of the canonical quadric over ℚ(√5) and the certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/t1r3/split.py` (Sage's Python), after
forms.py. Writes Paper60/OpusBases/T1R3/SplitData.lean and BranchData.lean.

The canonical model of X_Δ(25), Δ = {1, 7, 18, 24} (forms.py) is Q = C = 0 with
  Q = x₁² − x₀x₂ − x₁x₃ + 2x₂x₃ − x₃²
and the cubic C of forms.py. Let g = (1 + √5)/2 (g² = g + 1). In terms of the newforms f_m of the
characters χᵐ (χ(2) = ζ₅), Q is f₁f₄ − f₂f₃; the two rulings are f₂/f₁ = f₄/f₃ and f₃/f₁ = f₄/f₂.
The Möbius coordinates t = (d + d̄u)/(c + c̄u) with c = 2 − ζ₁₀ + ζ₅ − ζ₁₀³, d = 1 − ζ₅ on the first
ruling (and the roles of c, d exchanged on the second) are defined over ℚ(√5); scaled by
λ_u = 1 − 4g and λ_w = 4g − 3 (both of norm −19) they make both branch polynomials monic over ℤ[g]:
  Y₀ = x₀ − g x₁ + (g − 1) x₂ − g x₃,
  Y₁ = λ_u ((2 − g) x₀ + (g − 2) x₁ − x₃),
  Y₂ = λ_w ((g + 1) x₀ − g x₁ − (g + 1) x₃),
  Y₃ = −19 (x₀ − 2x₃),
  Y₀Y₃ − Y₁Y₂ = 19(g − 1) Q,   u = Y₁/Y₀,  w = Y₂/Y₀,  uw = Y₃/Y₀.
With Y = P X and N = ND · P⁻¹ (entries in ℤ[g]) this script computes

  * φ (4 × 4 over ℤ[g]): CF · C(P⁻¹(1, u, w, uw)) = Σ φ_kl u^k w^l =: F(u, w);
  * C'(y) = Σ φ_kl mono_kl(y) and the linear form ℓ* with C'(Px) = CF · C(x) + ℓ*(x) Q(x);
  * disc_w F(u, ·) = κ_u · G_u(u) and disc_u F(·, w) = κ_w · G_w(w), with G_u, G_w ∈ ℤ[g][T] monic of
    degree 12 (G = G0 + g G1, G0, G1 ∈ ℤ[T]);
  * N(det φ) and conj(det φ) · adj φ;
  * the prime p = 21851 (the smallest for which both reductions g ↦ r of G_u and G_w split into
    twelve distinct roots), the root lists, the Möbius counts: exactly 10 Möbius maps permute the
    roots of G_u mod p for either reduction, and none maps them onto the roots of G_w.

Every identity is emitted as a `linear_combination (cofactor) * hw` certificate, where
`hw : w ^ 2 = w + 1`; the cofactors are exact quotients by w² − w − 1 computed here.
"""
from pathlib import Path
from itertools import permutations
from sage.all import (QQ, ZZ, GF, NumberField, PolynomialRing, matrix, vector, lcm, gcd,
                      identity_matrix)

root = Path.cwd()
NS = "Paper60.OpusBases.T1R3.Split"

# ---------------------------------------------------------------- arithmetic over K = ℚ(g)
Qz = PolynomialRing(QQ, "z")
z = Qz.gen()
K = NumberField(z**2 - z - 1, "g")
g = K.gen()


def integral(c):
    return all(QQ(t).denominator() == 1 for t in K(c).list())


def conj(c):
    a, b = K(c).list()
    return a + b * (1 - g)


R = PolynomialRing(K, "x0,x1,x2,x3")
x0, x1, x2, x3 = R.gens()
Q = x1**2 - x0 * x2 - x1 * x3 + 2 * x2 * x3 - x3**2
C = (x0 * x1 * x2 - x1**2 * x2 - x0**2 * x3 + x0 * x2 * x3 + x1 * x2 * x3 - x2**2 * x3
     + x0 * x3**2 - x1 * x3**2)
# Q and C are those of forms.py (checked against the generated Data.lean)
dsrc = (root / "Paper60/OpusBases/T1R3/Data.lean").read_text()
assert ("theorem quad_check : ∀ n : Fin 76, -jq 0 2 n + jq 1 1 n - jq 1 3 n + 2 * jq 2 3 n"
        " - jq 3 3 n = 0") in dsrc
assert ("-cubeJet 0 0 3 n + cubeJet 0 1 2 n + cubeJet 0 2 3 n + cubeJet 0 3 3 n - cubeJet 1 1 2 n"
        " + cubeJet 1 2 3 n - cubeJet 1 3 3 n - cubeJet 2 2 3 n = 0") in dsrc
LU, LW = 1 - 4 * g, 4 * g - 3
Yp = [x0 - g * x1 + (g - 1) * x2 - g * x3,
      LU * ((2 - g) * x0 + (g - 2) * x1 - x3),
      LW * ((g + 1) * x0 - g * x1 - (g + 1) * x3),
      LU * LW * (x0 - 2 * x3)]
QC = 19 * (g - 1)
assert Yp[0] * Yp[3] - Yp[1] * Yp[2] == QC * Q
P = matrix(K, [[y.monomial_coefficient(v) for v in R.gens()] for y in Yp])
assert all(integral(c) for c in P.list())
Pinv = P.inverse()
ND = lcm([QQ(t).denominator() for c in Pinv.list() for t in c.list()])
Nm = ND * Pinv
assert all(integral(c) for c in Nm.list())

S = PolynomialRing(K, "u,w")
u, w = S.gens()
Xp = Pinv * vector(S, [1, u, w, u * w])
assert Q(*Xp) == 0
F0 = C(*Xp)
CF = lcm([QQ(t).denominator() for c in F0.coefficients() for t in c.list()])
F = CF * F0
phi = matrix(K, 4, 4, lambda k, l: F.coefficient({u: k, w: l}))
assert all(integral(c) for c in phi.list())
assert F == sum(phi[k, l] * u**k * w**l for k in range(4) for l in range(4))
detphi = phi.det()
assert detphi != 0
DETN = ZZ(detphi * conj(detphi))
ADJ = conj(detphi) * phi.adjugate()
assert ADJ * phi == DETN * identity_matrix(K, 4)
assert all(integral(c) for c in ADJ.list())


def mono(k, l, ys):
    m = min(k, l)
    return ys[0]**(3 - max(k, l)) * ys[1]**(k - m) * ys[2]**(l - m) * ys[3]**m


Cprime_at_Px = sum(phi[k, l] * mono(k, l, Yp) for k in range(4) for l in range(4))
ellS, rem = (Cprime_at_Px - CF * C).quo_rem(Q)
assert rem == 0 and ellS.degree() == 1
assert all(integral(c) for c in ellS.coefficients())

# the branch polynomials of the two rulings
KT = PolynomialRing(K, "T")
T = KT.gen()


def disc3(a, b, c, d):
    return b**2 * c**2 - 4 * a * c**3 - 4 * b**3 * d - 27 * a**2 * d**2 + 18 * a * b * c * d


def branch(ph):
    co = [sum(ph[k, l] * T**k for k in range(4)) for l in range(4)]
    D = disc3(co[3], co[2], co[1], co[0])
    kap = D.leading_coefficient()
    G = D / kap
    assert G.degree() == 12 and all(integral(c) for c in G.list())
    assert disc3(ph[3, 3], ph[3, 2], ph[3, 1], ph[3, 0]) == kap
    assert G.is_squarefree()
    G0 = [ZZ(K(c).list()[0]) for c in G.list()]
    G1 = [ZZ(K(c).list()[1]) for c in G.list()]
    assert G0[12] == 1 and G1[12] == 0
    return kap, G0, G1


phiT = phi.transpose()
KU, GU0, GU1 = branch(phi)
KW, GW0, GW1 = branch(phiT)
NKU, NKW = ZZ(KU * conj(KU)), ZZ(KW * conj(KW))


def cross(a, b, c, zz):
    return (zz - a) * (b - c) / ((zz - c) * (b - a))


def key(Rl, t):
    return sorted(int(cross(t[0], t[1], t[2], zz)) for zz in Rl if zz not in t)


def count(R1, R2):
    k0 = key(R1, (R1[0], R1[1], R1[2]))
    return sum(1 for t in permutations(R2, 3) if key(R2, t) == k0)


def roots_mod(G0, G1, r, pp):
    Fp = GF(pp)
    X = PolynomialRing(Fp, "X").gen()
    f = sum((Fp(a) + Fp(b) * r) * X**e for e, (a, b) in enumerate(zip(G0, G1)))
    rts = f.roots()
    if len(rts) != 12 or any(m != 1 for _, m in rts):
        return None
    return sorted(int(t) for t, _ in rts)


p = 21851
Fp = GF(p)
RR = sorted(int(t) for t, _ in PolynomialRing(Fp, "X")([-1, -1, 1]).roots())
assert len(RR) == 2
DATA = {}
for r in RR:
    SU = roots_mod(GU0, GU1, Fp(r), p)
    SW = roots_mod(GW0, GW1, Fp(r), p)
    assert SU is not None and SW is not None
    SUF, SWF = [Fp(t) for t in SU], [Fp(t) for t in SW]
    st, iso = count(SUF, SUF), count(SUF, SWF)
    assert st == 10 and iso == 0, (st, iso)
    DATA[r] = (SU, SW)

# ---------------------------------------------------------------- formal g and Lean printing
names = ["x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3", "v0", "v1", "v2", "v3", "u"]
B = PolynomialRing(QQ, names)
BW = PolynomialRing(B, "W")
W = BW.gen()
gens = dict(zip(names, B.gens()))
MOD = W**2 - W - 1


def lift(c):
    """An element a + b g of K as the formal a + b W."""
    a, b = K(c).list()
    return BW(a) + BW(b) * W


def lift_poly(f, vs):
    return sum(lift(c) * BW(m(*vs)) for c, m in zip(f.coefficients(), f.monomials()))


def cofactor(d):
    q, r = d.quo_rem(MOD)
    assert r == 0, r
    return q


def num(c):
    c = QQ(c)
    if c.denominator() == 1:
        return str(c) if c >= 0 else "(%s)" % c
    return "(%s/%s)" % (c.numerator(), c.denominator())


def lean_B(f):
    f = B(f)
    if f == 0:
        return "0"
    out = []
    for c, m in zip(f.coefficients(), f.monomials()):
        fac = []
        for v, e in zip(names, m.degrees()):
            if e == 1:
                fac.append(v)
            elif e > 1:
                fac.append("%s ^ %d" % (v, e))
        if not fac:
            out.append(num(c))
        elif c == 1:
            out.append(" * ".join(fac))
        else:
            out.append(num(c) + " * " + " * ".join(fac))
    return " + ".join(out)


def lean_BW(f, wname):
    f = BW(f)
    if f == 0:
        return "0"
    out = []
    for e, c in enumerate(f.list()):
        if c == 0:
            continue
        cs = lean_B(c)
        if e == 0:
            out.append(cs)
        elif e == 1:
            out.append("(%s) * %s" % (cs, wname))
        else:
            out.append("(%s) * %s ^ %d" % (cs, wname, e))
    return " + ".join(out)


def zw(c, wname):
    a, b = K(c).list()
    if b == 0:
        return num(a)
    if a == 0:
        return "%s * %s" % (num(b), wname)
    return "(%s * %s + %s)" % (num(b), wname, num(a))


xs = [gens["x%d" % i] for i in range(4)]
ys = [gens["y%d" % i] for i in range(4)]
vs = [gens["v%d" % i] for i in range(4)]
uu = gens["u"]

Yf = [sum(lift(P[a, i]) * xs[i] for i in range(4)) for a in range(4)]
XNf = [sum(lift(Nm[i, a]) * ys[a] for a in range(4)) for i in range(4)]
Qx = BW(Q.change_ring(QQ)(*xs))
Cx = BW(C.change_ring(QQ)(*xs))


def sub_x(f, vals):
    res = BW(0)
    for e, c in enumerate(f.list()):
        for cc, m in zip(c.coefficients(), c.monomials()):
            d = m.degrees()
            term = BW(cc)
            for i in range(4):
                term *= vals[i]**d[i]
            for j in range(4, len(names)):
                term *= BW(B.gen(j))**d[j]
            res += term * W**e
    return res


def sub_y(f, vals):
    res = BW(0)
    for e, c in enumerate(f.list()):
        for cc, m in zip(c.coefficients(), c.monomials()):
            d = m.degrees()
            term = BW(cc)
            for i in range(4):
                term *= BW(B.gen(i))**d[i]
            for i in range(4):
                term *= vals[i]**d[4 + i]
            for j in range(8, len(names)):
                term *= BW(B.gen(j))**d[j]
            res += term * W**e
    return res


Cpy = sum(lift(phi[k, l]) * mono(k, l, ys) for k in range(4) for l in range(4))
ellx = lift_poly(ellS, xs)

L = []
A = L.append
A("import Paper60.OpusBases.Genus4.Disc")
A("")
A("/-! Generated by certificates/opusbases/t1r3/split.py. The split coordinates `Y = PX` of the")
A("canonical quadric of `X_Δ(25)` (Table 1, row 3) over `ℚ(√5)`, the bidegree-`(3,3)` equation `φ`,")
A("the branch polynomials of both rulings, and their certificates. `w` stands for an element with")
A("`w² = w + 1`; `γ5` is `(1 + √5)/2`. -/")
A("")
A("namespace %s" % NS)
A("")
A("open Paper60.OpusBases.Genus4")
A("")
A("set_option maxHeartbeats 4000000")
A("set_option linter.unusedVariables false")
A("set_option linter.unusedSimpArgs false")
A("")
A("/-- `γ5 = (1 + √5)/2`. -/")
A("noncomputable def γ5 : ℂ := (1 + (Real.sqrt 5 : ℂ)) / 2")
A("")
A("theorem γ5_sq : γ5 ^ 2 = γ5 + 1 := by")
A("  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by")
A("    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num")
A("  unfold γ5")
A("  linear_combination h5 / 4")
A("")
A("/-- `a + bγ5 ≠ 0` when the norm `a² + ab − b²` is not zero. -/")
A("theorem ne_zero_of_norm (a b : ℚ) (h : a ^ 2 + a * b - b ^ 2 ≠ 0) : (b * γ5 + a : ℂ) ≠ 0 := by")
A("  intro e")
A("  apply h")
A("  have : ((a ^ 2 + a * b - b ^ 2 : ℚ) : ℂ) = 0 := by")
A("    push_cast")
A("    linear_combination (a + b - b * γ5) * e + b ^ 2 * γ5_sq")
A("  exact_mod_cast this")
A("")
A("section generic")
A("")
A("variable {A : Type*} [CommRing A]")
A("")
A("/-- The canonical quadric. -/")
A("def Qf (x0 x1 x2 x3 : A) : A := %s" % lean_B(Q.change_ring(QQ)(*[B.gen(i) for i in range(4)])))
A("")
A("/-- The canonical cubic. -/")
A("def Cf (x0 x1 x2 x3 : A) : A :=\n  %s" % lean_B(C.change_ring(QQ)(*[B.gen(i) for i in range(4)])))
A("")
for a in range(4):
    A("/-- Row %d of `P`: the split coordinate `Y_%d`. -/" % (a, a))
    A("def Y%d (w x0 x1 x2 x3 : A) : A := %s" % (a, " + ".join(
        "%s * x%d" % (zw(P[a, i], "w"), i) for i in range(4) if P[a, i] != 0)))
A("")
for i in range(4):
    A("/-- Row %d of `%d P⁻¹`. -/" % (i, ND))
    A("def XN%d (w y0 y1 y2 y3 : A) : A := %s" % (i, " + ".join(
        "%s * y%d" % (zw(Nm[i, a], "w"), a) for a in range(4) if Nm[i, a] != 0)))
A("")
A("/-- The cubic in the split coordinates: `Σ φ_kl mono_kl(y)`. -/")
A("def Cp (w y0 y1 y2 y3 : A) : A :=\n  %s" % " +\n  ".join(
    "%s * (%s)" % (zw(phi[k, l], "w"), lean_B(mono(k, l, ys))) for k in range(4) for l in range(4)
    if phi[k, l] != 0))
A("")
A("/-- The linear form `ℓ*` with `C'(Px) = %d C(x) + ℓ*(x) Q(x)`. -/" % CF)
A("def ellS (w x0 x1 x2 x3 : A) : A := %s" % " + ".join(
    "%s * x%d" % (zw(ellS.monomial_coefficient(v), "w"), i)
    for i, v in enumerate(R.gens()) if ellS.monomial_coefficient(v) != 0))
A("")
XARGS = "x0 x1 x2 x3"
YARGS = "y0 y1 y2 y3"
YofX = " ".join("(Y%d w %s)" % (a, XARGS) for a in range(4))
XofY = " ".join("(XN%d w %s)" % (i, YARGS) for i in range(4))
HW = "(hw : w ^ 2 = w + 1)"

cof = cofactor(Yf[0] * Yf[3] - Yf[1] * Yf[2] - lift(QC) * Qx)
A("theorem quad_id (w : A) %s (x0 x1 x2 x3 : A) :" % HW)
A("    Y0 w %s * Y3 w %s - Y1 w %s * Y2 w %s = %s * Qf %s := by"
  % (XARGS, XARGS, XARGS, XARGS, zw(QC, "w"), XARGS))
A("  simp only [Y0, Y1, Y2, Y3, Qf]")
A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
A("")
cof = cofactor(sub_y(Cpy, Yf) - CF * Cx - ellx * Qx)
A("theorem cubic_id (w : A) %s (x0 x1 x2 x3 : A) :" % HW)
A("    Cp w %s = %d * Cf %s + ellS w %s * Qf %s := by" % (YofX, CF, XARGS, XARGS, XARGS))
A("  simp only [Cp, Y0, Y1, Y2, Y3, Cf, ellS, Qf]")
A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
A("")
for i in range(4):
    cof = cofactor(sub_y(XNf[i], Yf) - ND * xs[i])
    A("theorem XN%d_Y (w : A) %s (x0 x1 x2 x3 : A) :" % (i, HW))
    A("    XN%d w %s = %d * x%d := by" % (i, YofX, ND, i))
    A("  simp only [XN%d, Y0, Y1, Y2, Y3]" % i)
    A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
    A("")
for a in range(4):
    cof = cofactor(sub_x(Yf[a], XNf) - ND * ys[a])
    A("theorem Y%d_XN (w : A) %s (y0 y1 y2 y3 : A) :" % (a, HW))
    A("    Y%d w %s = %d * y%d := by" % (a, XofY, ND, a))
    A("  simp only [Y%d, XN0, XN1, XN2, XN3]" % a)
    A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
    A("")
A("end generic")
A("")
A("noncomputable section")
A("")
A("/-- `P` as a complex matrix. -/")
A("def Pm : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(zw(P[a, i], "γ5") for i in range(4)) for a in range(4)))
A("")
A("/-- `φ k l` is the coefficient of `u^k w^l` in `F`. -/")
A("def phi : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(zw(phi[k, l], "γ5") for l in range(4)) for k in range(4)))
A("")
for k in range(4):
    for l in range(4):
        A("theorem phi_%d%d : phi %d %d = %s := rfl" % (k, l, k, l, zw(phi[k, l], "γ5")))
PHI = ", ".join("phi_%d%d" % (k, l) for k in range(4) for l in range(4))
A("")
A("/-- On the Segre quadric the cubic `C'` is `F`. -/")
A("theorem Cp_segre (T W : ℂ) : Cp γ5 1 T W (T * W) = evalF phi T W := by")
A("  simp only [Cp, evalF, coeffW, %s]" % PHI)
A("  ring")
A("")


def poly_str(G0, G1, var):
    terms = []
    for e, (a, b) in enumerate(zip(G0, G1)):
        c = K(a) + K(b) * g
        if c == 0:
            continue
        cs = zw(c, "γ5")
        terms.append(cs if e == 0 else ("%s * %s" % (cs, var) if e == 1 else
                                         "%s * %s ^ %d" % (cs, var, e)))
    return " + ".join(terms)


def disc_cert(ph, kap, G0, G1):
    cofu = [sum(lift(ph[k, l]) * uu**k for k in range(4)) for l in range(4)]
    Df = disc3(cofu[3], cofu[2], cofu[1], cofu[0])
    Gf = sum((BW(a) + BW(b) * W) * uu**e for e, (a, b) in enumerate(zip(G0, G1)))
    return cofactor(Df - lift(kap) * Gf)


A("/-- The branch polynomial of the first ruling. -/")
A("theorem disc_id (u : ℂ) :")
A("    discT phi u = %s * (%s) := by" % (zw(KU, "γ5"), poly_str(GU0, GU1, "u")))
A("  simp only [discT, disc3, coeffW, %s]" % PHI)
A("  linear_combination (%s) * γ5_sq" % lean_BW(disc_cert(phi, KU, GU0, GU1), "γ5"))
A("")
A("/-- The branch polynomial of the second ruling. -/")
A("theorem discW_id (w : ℂ) :")
A("    discT (fun i j ↦ phi j i) w = %s * (%s) := by" % (zw(KW, "γ5"), poly_str(GW0, GW1, "w")))
A("  simp only [discT, disc3, coeffW, %s]" % PHI)
A("  linear_combination (%s) * γ5_sq"
  % lean_BW(disc_cert(phiT, KW, GW0, GW1), "γ5").replace("u", "w"))
A("")
cof = cofactor(disc3(lift(phi[3, 3]), lift(phi[3, 2]), lift(phi[3, 1]), lift(phi[3, 0])) - lift(KU))
A("theorem lead_id : disc3 (phi 3 3) (phi 3 2) (phi 3 1) (phi 3 0) = %s := by" % zw(KU, "γ5"))
A("  simp only [disc3, phi_33, phi_32, phi_31, phi_30]")
A("  linear_combination (%s) * γ5_sq" % lean_BW(cof, "γ5"))
A("")
cof = cofactor(disc3(lift(phi[3, 3]), lift(phi[2, 3]), lift(phi[1, 3]), lift(phi[0, 3])) - lift(KW))
A("theorem leadW_id : disc3 (phi 3 3) (phi 2 3) (phi 1 3) (phi 0 3) = %s := by" % zw(KW, "γ5"))
A("  simp only [disc3, phi_33, phi_23, phi_13, phi_03]")
A("  linear_combination (%s) * γ5_sq" % lean_BW(cof, "γ5"))
A("")
for nm, kap, nk in [("kappaU", KU, NKU), ("kappaW", KW, NKW)]:
    a, b = K(kap).list()
    A("theorem %s_ne : %s ≠ 0 := by" % (nm, zw(kap, "γ5")))
    A("  have := ne_zero_of_norm (%s) (%s) (by norm_num)" % (num(a), num(b)))
    A("  push_cast at this")
    A("  exact this")
    A("")
A("/-- `φ` is invertible (`N(det φ) = %d`; the cofactors are `conj(det φ) · adj φ`). -/" % DETN)
A("theorem phi_ker (v0 v1 v2 v3 : ℂ)")
for k in range(4):
    A("    (h%d : phi %d 0 * v0 + phi %d 1 * v1 + phi %d 2 * v2 + phi %d 3 * v3 = 0)%s"
      % (k, k, k, k, k, " :" if k == 3 else ""))
A("    v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by")
A("  simp only [%s] at h0 h1 h2 h3" % PHI)
for j in range(4):
    d = DETN * vs[j] - sum(lift(ADJ[j, k]) * sum(lift(phi[k, l]) * vs[l] for l in range(4))
                            for k in range(4))
    cof = cofactor(d)
    A("  have e%d : (%s : ℂ) * v%d = 0 := by" % (j, DETN, j))
    A("    linear_combination %s + (%s) * γ5_sq" % (
        " + ".join("%s * h%d" % (zw(ADJ[j, k], "γ5"), k) for k in range(4)), lean_BW(cof, "γ5")))
A("  have hd : (%s : ℂ) ≠ 0 := by norm_num" % DETN)
A("  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd,")
A("    (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd⟩")
A("")
A("end")
A("")
A("end %s" % NS)
A("")
out = root / "Paper60/OpusBases/T1R3/SplitData.lean"
out.write_text("\n".join(L))

# ---------------------------------------------------------------- BranchData.lean


def zpoly(G):
    terms = []
    for e, c in enumerate(G):
        if c == 0:
            continue
        mono_ = "1" if e == 0 else ("X" if e == 1 else "X ^ %d" % e)
        if e == 0:
            terms.append("C %s" % num(c))
        elif c == 1:
            terms.append(mono_)
        else:
            terms.append("C %s * %s" % (num(c), mono_))
    return " + ".join(terms) if terms else "0"


def evstr(G, var):
    terms = []
    for e, c in enumerate(G):
        if c == 0:
            continue
        if e == 0:
            terms.append(num(c))
        elif e == 1:
            terms.append("%s * %s" % (num(c), var))
        else:
            terms.append("%s * %s ^ %d" % (num(c), var, e))
    return " + ".join(terms) if terms else "0"


L = []
A = L.append
A("import Paper60.OpusBases.T1R3.LiftG")
A("")
A("/-! Generated by certificates/opusbases/t1r3/split.py. The branch polynomials")
A("`G_u = GU0 + γ5 GU1` and `G_w = GW0 + γ5 GW1` of the two rulings of `X_Δ(25)` (Table 1, row 3;")
A("`T1R3.Split.disc_id`, `discW_id`) and their reductions modulo `p = %d`, where" % p)
A("`X² − X − 1 = (X − %d)(X − %d)`. For both reductions `γ5 ↦ r` the two polynomials have twelve" % (RR[0], RR[1]))
A("distinct roots; the Möbius count of `OpusFour.Mobius` is `10` for the roots of `G_u`, and no")
A("ordered triple of roots of `G_w` has the cross ratios of the first three roots of `G_u`. -/")
A("")
A("namespace Paper60.OpusBases.T1R3.Branch")
A("")
A("open Polynomial")
A("")
A("set_option maxRecDepth 100000")
A("")
A("local instance : Fact (Nat.Prime %d) := ⟨by norm_num⟩" % p)
A("")
for nm, G in [("GU0", GU0), ("GU1", GU1), ("GW0", GW0), ("GW1", GW1)]:
    A("noncomputable def %s : ℤ[X] :=\n  %s" % (nm, zpoly(G)))
    A("")
A("/-- The roots of `X² − X − 1` modulo `%d`. -/" % p)
A("abbrev r₁ : ZMod %d := %d" % (p, RR[0]))
A("abbrev r₂ : ZMod %d := %d" % (p, RR[1]))
A("")
A("theorem r_sum : r₁ + r₂ = 1 := by decide")
A("theorem r_prod : r₁ * r₂ = -1 := by decide")
A("")
for idx, r in enumerate(RR):
    SU, SW = DATA[r]
    for nm, SL in [("SU", SU), ("SW", SW)]:
        A("abbrev %s%d : List (ZMod %d) := [%s]" % (nm, idx + 1, p, ", ".join(map(str, SL))))
    A("")
for nm, G0, G1 in [("U", GU0, GU1), ("W", GW0, GW1)]:
    A("theorem G%s0_monic : G%s0.Monic := by" % (nm, nm))
    A("  unfold G%s0" % nm)
    A("  monicity!")
    A("")
    A("theorem G%s0_natDegree : G%s0.natDegree = 12 := by" % (nm, nm))
    A("  unfold G%s0" % nm)
    A("  compute_degree!")
    A("")
    A("theorem G%s1_natDegree : G%s1.natDegree < G%s0.natDegree := by" % (nm, nm, nm))
    A("  rw [G%s0_natDegree]" % nm)
    A("  have : G%s1.natDegree ≤ 11 := by" % nm)
    A("    unfold G%s1" % nm)
    A("    compute_degree")
    A("  omega")
    A("")
    A("theorem root%s (r s : ZMod %d)" % (nm, p))
    A("    (h : (%s) + r * (%s) = 0) :" % (evstr(G0, "s"), evstr(G1, "s")))
    A("    (LiftG.twist G%s0 G%s1 r).IsRoot s := by" % (nm, nm))
    A("  rw [IsRoot, LiftG.twist_eval]")
    A("  simp only [eval_map, G%s0, G%s1]" % (nm, nm))
    A("  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom]")
    A("  push_cast")
    A("  linear_combination h")
    A("")
for idx, r in enumerate(RR):
    for nm, G0, G1 in [("SU", GU0, GU1), ("SW", GW0, GW1)]:
        lst = "%s%d" % (nm, idx + 1)
        rn = "r₁" if idx == 0 else "r₂"
        A("theorem %s_roots : %s.all (fun s ↦ decide" % (lst, lst))
        A("    ((%s) + %s * (%s) = 0)) = true := by" % (evstr(G0, "s"), rn, evstr(G1, "s")))
        A("  decide +kernel")
        A("")
        A("theorem %s_nodup : %s.Nodup := by decide +kernel" % (lst, lst))
        A("")
        A("theorem %s_isRoot : ∀ s ∈ %s, (LiftG.twist G%s0 G%s1 %s).IsRoot s := fun s hs ↦"
          % (lst, lst, nm[1], nm[1], rn))
        A("  root%s %s s (of_decide_eq_true (List.all_eq_true.mp %s_roots s hs))" % (nm[1], rn, lst))
        A("")
for idx in range(2):
    A("theorem stabU%d : OpusFour.Mobius.stabCountF SU%d = 10 := by" % (idx + 1, idx + 1))
    A("  rw [← OpusFour.Sextics.stabCount_eq_stabCountF]")
    A("  decide +kernel")
    A("")
    A("theorem isoUW%d : LiftG.isoCountF SU%d SW%d = 0 := by" % (idx + 1, idx + 1, idx + 1))
    A("  rw [← LiftG.isoCount_eq_isoCountF]")
    A("  decide +kernel")
    A("")
A("end Paper60.OpusBases.T1R3.Branch")
A("")
(root / "Paper60/OpusBases/T1R3/BranchData.lean").write_text("\n".join(L))

print("P =", P.list())
print("ND =", ND, " CF =", CF, " QC =", QC, " kappa_u =", KU, " kappa_w =", KW, " N(det phi) =", DETN)
print("phi =", phi.list())
print("ellS =", ellS)
print("p =", p, " r =", RR)
