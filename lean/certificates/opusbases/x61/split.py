"""X₀(61): the split coordinates of the canonical quadric over ℚ(i) and the certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/x61/split.py` (Sage's Python). Writes
Paper60/OpusBases/X61/SplitData.lean.

The canonical model of X₀(61) in the coordinates x_j = 2f_j (Sections.lean: `r_quad`, `r_cubic`) is
Q = C = 0 in ℙ³ with
  Q = X₁² − X₀X₂ + X₁X₂ + 2X₂² − X₀X₃ + X₁X₃ − X₂X₃ + X₃²,
  C = 2X₁³ + 6X₁²X₂ + 5X₁X₂² + 6X₂³ − 2X₀²X₃ − 2X₀X₁X₃ − 4X₁²X₃ + 2X₁X₂X₃ − 10X₂²X₃
      + 4X₀X₃² − 5X₁X₃² + 6X₂X₃² − 4X₃³.
Over K = ℚ(s), s² = −1, the quadric splits (certificates/opusbases/explore-shift8/genus4-irrational,
models_data.txt, N = 61):
  Y₀ = X₀ − X₁ − X₂, Y₁ = sX₁ − X₂ + X₃, Y₂ = sX₁ + X₂ − X₃, Y₃ = −X₂ − X₃,   Y₀Y₃ − Y₁Y₂ = Q.
The Möbius change t = Y₁/Y₀ = (u + s)/(u − s) of the first ruling coordinate puts the twelve
branch points of the first ruling over ℚ; they are the roots of a polynomial with leading
coefficient 5, so the coordinate used here is 5u, whose branch polynomial G is monic:
  Y'₀ = Y₁ − Y₀,  Y'₁ = 5s(Y₀ + Y₁),  Y'₂ = Y₃ − Y₂,  Y'₃ = 5s(Y₂ + Y₃),
  Y'₀Y'₃ − Y'₁Y'₂ = −10s Q,   u = Y'₁/Y'₀,  w = Y'₂/Y'₀,  uw = Y'₃/Y'₀.
With Y' = P'X and N = ND · P'⁻¹ (entries in ℤ[s]) this script computes

  * φ' (4 × 4 over ℤ[s]): CF · C(P'⁻¹(1, u, w, uw)) = Σ φ'_kl u^k w^l =: F'(u, w);
  * C'(y) = Σ φ'_kl mono_kl(y), mono_kl = y₀^(3−max) y₁^(k−min) y₂^(l−min) y₃^min, and the linear
    form ℓ* with C'(P'x) = CF · C(x) + ℓ*(x) Q(x);
  * disc_w F'(u, ·) = KAPPA · G(u), G ∈ ℤ[u] monic of degree 12, KAPPA a rational integer;
  * the adjugate of φ' (det φ' is a rational integer);
  * the twelve roots of G modulo p = 3112295429 and their Möbius stabiliser count (1).

Every identity is emitted as a `linear_combination (cofactor) * hw` certificate, where
`hw : w ^ 2 = -1`; the cofactors are exact quotients by w² + 1 computed here.
"""
from pathlib import Path
from sage.all import (QQ, ZZ, GF, NumberField, PolynomialRing, matrix, vector, lcm, gcd,
                      identity_matrix)

root = Path.cwd()
NS = "Paper60.OpusBases.X61.Split"

# ---------------------------------------------------------------- arithmetic over K = ℚ(i)
Qz = PolynomialRing(QQ, "z")
z = Qz.gen()
K = NumberField(z**2 + 1, "s")
s = K.gen()


def integral(c):
    return all(QQ(t).denominator() == 1 for t in K(c).list())


R = PolynomialRing(K, "x0,x1,x2,x3")
x0, x1, x2, x3 = R.gens()
Q = x1**2 - x0 * x2 + x1 * x2 + 2 * x2**2 - x0 * x3 + x1 * x3 - x2 * x3 + x3**2
C = (2 * x1**3 + 6 * x1**2 * x2 + 5 * x1 * x2**2 + 6 * x2**3 - 2 * x0**2 * x3 - 2 * x0 * x1 * x3
     - 4 * x1**2 * x3 + 2 * x1 * x2 * x3 - 10 * x2**2 * x3 + 4 * x0 * x3**2 - 5 * x1 * x3**2
     + 6 * x2 * x3**2 - 4 * x3**3)
# Q and C are those of forms.py (same text there)
src = (root / "certificates/opusbases/x61/forms.py").read_text()
assert "Qp = X[1]**2 - X[0]*X[2] + X[1]*X[2] + 2*X[2]**2 - X[0]*X[3] + X[1]*X[3] - X[2]*X[3] + X[3]**2" in src
Ys = [x0 - x1 - x2, s * x1 - x2 + x3, s * x1 + x2 - x3, -x2 - x3]
assert Ys[0] * Ys[3] - Ys[1] * Ys[2] == Q
Yp = [Ys[1] - Ys[0], 5 * s * (Ys[0] + Ys[1]), Ys[3] - Ys[2], 5 * s * (Ys[2] + Ys[3])]
QC = -10 * s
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
assert gcd([ZZ(t) for c in F.coefficients() for t in c.list()] + [CF]) == 1
phi = matrix(K, 4, 4, lambda k, l: F.coefficient({u: k, w: l}))
assert all(integral(c) for c in phi.list())
assert F == sum(phi[k, l] * u**k * w**l for k in range(4) for l in range(4))
detphi = phi.det()
assert detphi in QQ and detphi != 0
detphi = ZZ(detphi)
adj = phi.adjugate()
assert adj * phi == detphi * identity_matrix(K, 4)
assert all(integral(c) for c in adj.list())


def mono(k, l, ys):
    m = min(k, l)
    return ys[0]**(3 - max(k, l)) * ys[1]**(k - m) * ys[2]**(l - m) * ys[3]**m


Cprime_at_Px = sum(phi[k, l] * mono(k, l, Yp) for k in range(4) for l in range(4))
ellS, rem = (Cprime_at_Px - CF * C).quo_rem(Q)
assert rem == 0 and ellS.degree() == 1
assert all(integral(c) for c in ellS.coefficients())

# the branch polynomial of the first ruling
KT = PolynomialRing(K, "T")
T = KT.gen()


def disc3(a, b, c, d):
    return b**2 * c**2 - 4 * a * c**3 - 4 * b**3 * d - 27 * a**2 * d**2 + 18 * a * b * c * d


co = [sum(phi[k, l] * T**k for k in range(4)) for l in range(4)]
D = disc3(co[3], co[2], co[1], co[0])
# G(u) = 5¹¹ g(u/5), g = 5u¹² − 304u¹¹ − 426u¹⁰ + … − 1011 the branch polynomial in the
# coordinate u/5 (models_data.txt; constant term first)
G0 = [-1011, -10640, -40970, -74480, -71973, -26784, 60500, 100384, 63411, 13872, -426, -304, 5]
G = [ZZ(c * 5**(11 - e)) for e, c in enumerate(G0)]
assert G[12] == 1
KAPPA = D.leading_coefficient()
assert KAPPA in QQ and KAPPA != 0
KAPPA = ZZ(KAPPA)
assert D == KAPPA * KT(G)
assert disc3(phi[3, 3], phi[3, 2], phi[3, 1], phi[3, 0]) == KAPPA
assert PolynomialRing(QQ, "T")(G).is_squarefree()

# roots of g modulo p and the stabiliser count
p = 3112295429
ROOTS = [417660522, 958086156, 1239491956, 1396579418, 1805224586, 1856723983, 1910309649,
         2319971203, 2367169567, 2404581983, 2479269160, 2631000124]
Fp = GF(p)
gp = PolynomialRing(Fp, "X")(G)
assert sorted(int(r) for r in gp.roots(multiplicities=False)) == ROOTS


def cross(a, b, c, zz):
    return (zz - a) * (b - c) / ((zz - c) * (b - a))


def key(Rl, t):
    return sorted(int(cross(t[0], t[1], t[2], zz)) for zz in Rl if zz not in t)


Rl = [Fp(r) for r in ROOTS]
k0 = key(Rl, (Rl[0], Rl[1], Rl[2]))
stab = sum(1 for a in Rl for b in Rl for c in Rl
           if a != b and a != c and b != c and key(Rl, (a, b, c)) == k0)
assert stab == 1

# ---------------------------------------------------------------- formal s and Lean printing
# Formal ring ℚ[x0..x3, y0..y3, v0..v3, u][W]; cofactors are quotients by W² + 1.
names = ["x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3", "v0", "v1", "v2", "v3", "u"]
B = PolynomialRing(QQ, names)
BW = PolynomialRing(B, "W")
W = BW.gen()
gens = dict(zip(names, B.gens()))
MOD = W**2 + 1


def lift(c):
    """An element a + b s of K as the formal a + b W."""
    a, b = K(c).list()
    return BW(a) + BW(b) * W


def lift_poly(f, vs):
    """A polynomial over K in the generators of its parent, evaluated at the formal `vs`."""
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
    """An element of B as a Lean expression."""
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
    """An element of BW as a Lean expression in the variable `wname` standing for s."""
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
    """a + b s as a Lean expression."""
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

Yf = [sum(lift(P[a, i]) * xs[i] for i in range(4)) for a in range(4)]       # Y'_a(x)
XNf = [sum(lift(Nm[i, a]) * ys[a] for a in range(4)) for i in range(4)]     # (ND P'⁻¹ y)_i
Qx = BW(Q.change_ring(QQ)(*xs))
Cx = BW(C.change_ring(QQ)(*xs))


def sub_x(f, vals):
    """Substitute the formal x0..x3 by `vals` (elements of BW) in f ∈ BW."""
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
    """Substitute the formal y0..y3 by `vals` in f ∈ BW."""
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


Cpy = sum(lift(phi[k, l]) * mono(k, l, ys) for k in range(4) for l in range(4))   # C'(y)
ellx = lift_poly(ellS, xs)

L = []
A = L.append
A("import Paper60.OpusBases.Genus4.Disc")
A("")
A("/-! Generated by certificates/opusbases/x61/split.py. The split coordinates `Y' = P'X` of the")
A("canonical quadric of `X₀(61)` over `ℚ(i)`, the bidegree-`(3,3)` equation `φ'`, and their")
A("certificates. `w` stands for an element with `w² = −1`; `σ` is the complex number `i`. -/")
A("")
A("namespace %s" % NS)
A("")
A("open Paper60.OpusBases.Genus4")
A("")
A("set_option maxHeartbeats 4000000")
A("set_option linter.unusedVariables false")
A("set_option linter.unusedSimpArgs false")
A("")
A("/-- `σ = i`. -/")
A("noncomputable def σ : ℂ := Complex.I")
A("")
A("theorem σ_sq : σ ^ 2 = -1 := Complex.I_sq")
A("")
A("theorem σ_ne : σ ≠ 0 := Complex.I_ne_zero")
A("")
A("section generic")
A("")
A("variable {A : Type*} [CommRing A]")
A("")
A("/-- The canonical quadric of `X₀(61)`. -/")
A("def Qf (x0 x1 x2 x3 : A) : A := %s" % lean_B(Q.change_ring(QQ)(*[B.gen(i) for i in range(4)])))
A("")
A("/-- The canonical cubic of `X₀(61)`. -/")
A("def Cf (x0 x1 x2 x3 : A) : A :=\n  %s" % lean_B(C.change_ring(QQ)(*[B.gen(i) for i in range(4)])))
A("")
for a in range(4):
    A("/-- Row %d of `P'`: the split coordinate `Y'_%d`. -/" % (a, a))
    A("def Y%d (w x0 x1 x2 x3 : A) : A := %s" % (a, " + ".join(
        "%s * x%d" % (zw(P[a, i], "w"), i) for i in range(4) if P[a, i] != 0)))
A("")
for i in range(4):
    A("/-- Row %d of `%d P'⁻¹`. -/" % (i, ND))
    A("def XN%d (w y0 y1 y2 y3 : A) : A := %s" % (i, " + ".join(
        "%s * y%d" % (zw(Nm[i, a], "w"), a) for a in range(4) if Nm[i, a] != 0)))
A("")
A("/-- The cubic in the split coordinates: `Σ φ'_kl mono_kl(y)`. -/")
A("def Cp (w y0 y1 y2 y3 : A) : A :=\n  %s" % " +\n  ".join(
    "%s * (%s)" % (zw(phi[k, l], "w"), lean_B(mono(k, l, ys))) for k in range(4) for l in range(4)))
A("")
A("/-- The linear form `ℓ*` with `C'(P'x) = %d C(x) + ℓ*(x) Q(x)`. -/" % CF)
A("def ellS (w x0 x1 x2 x3 : A) : A := %s" % " + ".join(
    "%s * x%d" % (zw(ellS.monomial_coefficient(v), "w"), i)
    for i, v in enumerate(R.gens()) if ellS.monomial_coefficient(v) != 0))
A("")
XARGS = "x0 x1 x2 x3"
YARGS = "y0 y1 y2 y3"
YofX = " ".join("(Y%d w %s)" % (a, XARGS) for a in range(4))
XofY = " ".join("(XN%d w %s)" % (i, YARGS) for i in range(4))
HW = "(hw : w ^ 2 = -1)"

cof = cofactor(Yf[0] * Yf[3] - Yf[1] * Yf[2] - lift(QC) * Qx)
A("theorem quad_id (w : A) %s (x0 x1 x2 x3 : A) :" % HW)
A("    Y0 w %s * Y3 w %s - Y1 w %s * Y2 w %s = (%s) * Qf %s := by"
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
A("/-- `P'` as a complex matrix. -/")
A("def Pm : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(zw(P[a, i], "σ") for i in range(4)) for a in range(4)))
A("")
A("/-- `φ' k l` is the coefficient of `u^k w^l` in `F'`. -/")
A("def phi : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(zw(phi[k, l], "σ") for l in range(4)) for k in range(4)))
A("")
for k in range(4):
    for l in range(4):
        A("theorem phi_%d%d : phi %d %d = %s := rfl" % (k, l, k, l, zw(phi[k, l], "σ")))
PHI = "[" + ", ".join("phi_%d%d" % (k, l) for k in range(4) for l in range(4)) + "]"
A("")
A("/-- On the Segre quadric the cubic `C'` is `F'`. -/")
A("theorem Cp_segre (T W : ℂ) : Cp σ 1 T W (T * W) = evalF phi T W := by")
A("  simp only [Cp, evalF, coeffW, %s]" % PHI[1:-1])
A("  ring")
A("")
A("/-- The branch polynomial of the first ruling. -/")
gstr = " + ".join(
    (num(c) if e == 0 else ("%s * u" % num(c) if e == 1 else "%s * u ^ %d" % (num(c), e)))
    for e, c in enumerate(G))
cofu = [sum(lift(phi[k, l]) * uu**k for k in range(4)) for l in range(4)]
Df = disc3(cofu[3], cofu[2], cofu[1], cofu[0])
cof = cofactor(Df - KAPPA * sum(c * uu**e for e, c in enumerate(G)))
A("theorem disc_id (u : ℂ) :")
A("    discT phi u = %d * (%s) := by" % (KAPPA, gstr))
A("  simp only [discT, disc3, coeffW, %s]" % PHI[1:-1])
A("  linear_combination (%s) * σ_sq" % lean_BW(cof, "σ"))
A("")
cof = cofactor(disc3(lift(phi[3, 3]), lift(phi[3, 2]), lift(phi[3, 1]), lift(phi[3, 0])) - KAPPA)
A("theorem lead_id : disc3 (phi 3 3) (phi 3 2) (phi 3 1) (phi 3 0) = %d := by" % KAPPA)
A("  simp only [disc3, phi_33, phi_32, phi_31, phi_30]")
A("  linear_combination (%s) * σ_sq" % lean_BW(cof, "σ"))
A("")
A("/-- `φ'` is invertible (`det φ' = %d`; the cofactors are the rows of the adjugate). -/" % detphi)
A("theorem phi_ker (v0 v1 v2 v3 : ℂ)")
for k in range(4):
    A("    (h%d : phi %d 0 * v0 + phi %d 1 * v1 + phi %d 2 * v2 + phi %d 3 * v3 = 0)%s"
      % (k, k, k, k, k, " :" if k == 3 else ""))
A("    v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by")
A("  simp only [%s] at h0 h1 h2 h3" % PHI[1:-1])
for j in range(4):
    d = detphi * vs[j] - sum(lift(adj[j, k]) * sum(lift(phi[k, l]) * vs[l] for l in range(4))
                              for k in range(4))
    cof = cofactor(d)
    A("  have e%d : (%s : ℂ) * v%d = 0 := by" % (j, detphi, j))
    A("    linear_combination %s + (%s) * σ_sq" % (
        " + ".join("%s * h%d" % (zw(adj[j, k], "σ"), k) for k in range(4)), lean_BW(cof, "σ")))
A("  have hd : (%s : ℂ) ≠ 0 := by norm_num" % detphi)
A("  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd,")
A("    (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd⟩")
A("")
A("end")
A("")
A("end %s" % NS)
A("")
out = root / "Paper60/OpusBases/X61/SplitData.lean"
out.write_text("\n".join(L))
print("wrote", out)
print("P' =", P.list())
print("ND =", ND, " CF =", CF, " QC =", QC, " KAPPA =", KAPPA, " det phi =", detphi)
print("ND P'^-1 =", Nm.list())
print("phi =", phi.list())
print("ellS =", ellS)
print("g =", G)
print("roots mod %d:" % p, ROOTS, " stab =", stab)
