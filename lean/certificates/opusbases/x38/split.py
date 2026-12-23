"""X₀(38): the split coordinates of the canonical quadric over ℚ(ω) and the ω-certificates.

Run from lean/ with `python3 -B certificates/opusbases/x38/split.py` (Sage's Python). Writes
Paper60/OpusBases/X38/SplitData.lean.

The canonical model of X₀(38) (Sections.lean: `r_quad`, `r_cubic`) is Q = C = 0 in ℙ³ with
  Q = X₁² − X₀X₂ + X₂² + X₁X₃ + X₂X₃ + X₃²,
  C = X₁³ − 3X₀X₂² + 3X₁X₂² + 2X₂³ − X₀²X₃ − 2X₀X₂X₃ + 7X₁X₂X₃ + 3X₂²X₃ − X₀X₃² + 4X₁X₃² + 3X₂X₃² + X₃³.
Over K = ℚ(ω), ω² + ω + 1 = 0, s = √−3 = 2ω + 1, the quadric splits:
  Y₀ = X₀ − 2X₁ − 2X₃, Y₁ = ω(X₁ − X₂) − X₃, Y₂ = (1 + ω)(X₁ − X₂) + X₃, Y₃ = −X₂,
  Y₀Y₃ − Y₁Y₂ = Q.
After the Möbius change t = Y₁/Y₀ = (u − 2s − 3)/(2u − 2s) of the first ruling coordinate, which
puts the twelve branch points of the first ruling over ℚ,
  Y'₀ = Y₀ − 2Y₁, Y'₁ = (2s + 3)Y₀ − 2sY₁, Y'₂ = Y₂ − 2Y₃, Y'₃ = (2s + 3)Y₂ − 2sY₃,
  Y'₀Y'₃ − Y'₁Y'₂ = (4ω + 8) Q,   u = Y'₁/Y'₀,  w = Y'₂/Y'₀,  uw = Y'₃/Y'₀.
With Y' = P'X and N = 12 P'⁻¹ (entries in ℤ[ω]) this script computes

  * φ' (4 × 4 over ℤ[ω]): 432 · C(P'⁻¹(1, u, w, uw)) = Σ φ'_kl u^k w^l =: F'(u, w);
  * C'(y) = Σ φ'_kl mono_kl(y), mono_kl = y₀^(3−max) y₁^(k−min) y₂^(l−min) y₃^min, and the linear
    form ℓ* with C'(P'x) = 432 C(x) + ℓ*(x) Q(x);
  * disc_w F'(u, ·) = 108 g(u), g ∈ ℤ[u] monic of degree 12;
  * the adjugate of φ' (det φ' = −549504);
  * the twelve roots of g modulo 59699 and their Möbius stabiliser count (2).

Every identity is emitted as a `linear_combination (cofactor) * hw` certificate, where
`hw : w ^ 2 = -w - 1`; the cofactors are exact quotients by w² + w + 1 computed here.
"""
from pathlib import Path
from sage.all import (QQ, ZZ, GF, NumberField, PolynomialRing, matrix, vector, lcm, identity_matrix)

root = Path.cwd()
NS = "Paper60.OpusBases.X38.Split"

# ---------------------------------------------------------------- arithmetic over K = ℚ(ω)
Qz = PolynomialRing(QQ, "z")
z = Qz.gen()
K = NumberField(z**2 + z + 1, "om")
om = K.gen()
s = 2 * om + 1
assert s**2 == -3

R = PolynomialRing(K, "x0,x1,x2,x3")
x0, x1, x2, x3 = R.gens()
Q = x1**2 - x0 * x2 + x2**2 + x1 * x3 + x2 * x3 + x3**2
C = (x1**3 - 3 * x0 * x2**2 + 3 * x1 * x2**2 + 2 * x2**3 - x0**2 * x3 - 2 * x0 * x2 * x3
     + 7 * x1 * x2 * x3 + 3 * x2**2 * x3 - x0 * x3**2 + 4 * x1 * x3**2 + 3 * x2 * x3**2 + x3**3)
Ys = [x0 - 2 * x1 - 2 * x3, om * (x1 - x2) - x3, (1 + om) * (x1 - x2) + x3, -x2]
assert Ys[0] * Ys[3] - Ys[1] * Ys[2] == Q
Yp = [Ys[0] - 2 * Ys[1], (2 * s + 3) * Ys[0] - 2 * s * Ys[1],
      Ys[2] - 2 * Ys[3], (2 * s + 3) * Ys[2] - 2 * s * Ys[3]]
assert Yp[0] * Yp[3] - Yp[1] * Yp[2] == (4 * om + 8) * Q
P = matrix(K, [[y.monomial_coefficient(v) for v in R.gens()] for y in Yp])
Pinv = P.inverse()
Nm = 12 * Pinv
assert all(c.denominator() == 1 for c in Nm.list())
assert all(c.denominator() == 1 for c in P.list())

S = PolynomialRing(K, "u,w")
u, w = S.gens()
Xp = Pinv * vector(S, [1, u, w, u * w])
assert Q(*Xp) == 0
F = 432 * C(*Xp)
phi = matrix(K, 4, 4, lambda k, l: F.coefficient({u: k, w: l}))
assert all(c.denominator() == 1 for c in phi.list())
assert F == sum(phi[k, l] * u**k * w**l for k in range(4) for l in range(4))
detphi = phi.det()
assert detphi == -549504
adj = phi.adjugate()
assert adj * phi == detphi * identity_matrix(K, 4)


def mono(k, l, ys):
    m = min(k, l)
    return ys[0]**(3 - max(k, l)) * ys[1]**(k - m) * ys[2]**(l - m) * ys[3]**m


Cprime_at_Px = sum(phi[k, l] * mono(k, l, Yp) for k in range(4) for l in range(4))
ellS, rem = (Cprime_at_Px - 432 * C).quo_rem(Q)
assert rem == 0 and ellS.degree() == 1
assert all(c.denominator() == 1 for c in ellS.coefficients())

# the branch polynomial of the first ruling
KT = PolynomialRing(K, "T")
T = KT.gen()


def disc3(a, b, c, d):
    return b**2 * c**2 - 4 * a * c**3 - 4 * b**3 * d - 27 * a**2 * d**2 + 18 * a * b * c * d


co = [sum(phi[k, l] * T**k for k in range(4)) for l in range(4)]
D = disc3(co[3], co[2], co[1], co[0])
G = [538731, -548208, 14094, -187110, 251991, -239760, 109296, -21492, -243, 864, -78, -6, 1]
assert D == 108 * KT(G)
assert disc3(phi[3, 3], phi[3, 2], phi[3, 1], phi[3, 0]) == 108

# roots of g modulo p and the stabiliser count
p = 59699
ROOTS = [8193, 10189, 16976, 17007, 24929, 34173, 34785, 43346, 53036, 55884, 59688, 59693]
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
assert stab == 2

# ---------------------------------------------------------------- formal ω and Lean printing
# Formal ring ℚ[x0..x3, y0..y3, v0..v3, u][W]; cofactors are quotients by W² + W + 1.
names = ["x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3", "v0", "v1", "v2", "v3", "u"]
B = PolynomialRing(QQ, names)
BW = PolynomialRing(B, "W")
W = BW.gen()
gens = dict(zip(names, B.gens()))
MOD = W**2 + W + 1


def lift(c):
    """An element a + b ω of K as the formal a + b W."""
    a, b = c.list()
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
    """An element of BW as a Lean expression in the variable `wname` standing for ω."""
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
    """a + b ω as a Lean expression."""
    a, b = c.list()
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
XNf = [sum(lift(Nm[i, a]) * ys[a] for a in range(4)) for i in range(4)]     # (12 P'⁻¹ y)_i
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
A("import Paper60.NextCountsWork.L21Eis")
A("import Paper60.OpusBases.Genus4.Disc")
A("")
A("/-! Generated by certificates/opusbases/x38/split.py. The split coordinates `Y' = P'X` of the")
A("canonical quadric of `X₀(38)` over `ℚ(ω)`, the bidegree-`(3,3)` equation `φ'`, and their")
A("`ω`-certificates. `w` stands for an element with `w² = −w − 1`. -/")
A("")
A("namespace %s" % NS)
A("")
A("open Paper60.L21 (ω ω_sq)")
A("open Paper60.OpusBases.Genus4")
A("")
A("set_option maxHeartbeats 4000000")
A("set_option linter.unusedVariables false")
A("set_option linter.unusedSimpArgs false")
A("")
A("section generic")
A("")
A("variable {A : Type*} [CommRing A]")
A("")
A("/-- The canonical quadric of `X₀(38)`. -/")
A("def Qf (x0 x1 x2 x3 : A) : A := %s" % lean_B(Q.change_ring(QQ)(*[B.gen(i) for i in range(4)])))
A("")
A("/-- The canonical cubic of `X₀(38)`. -/")
A("def Cf (x0 x1 x2 x3 : A) : A :=\n  %s" % lean_B(C.change_ring(QQ)(*[B.gen(i) for i in range(4)])))
A("")
for a in range(4):
    A("/-- Row %d of `P'`: the split coordinate `Y'_%d`. -/" % (a, a))
    A("def Y%d (w x0 x1 x2 x3 : A) : A := %s" % (a, " + ".join(
        "%s * x%d" % (zw(P[a, i], "w"), i) for i in range(4) if P[a, i] != 0)))
A("")
for i in range(4):
    A("/-- Row %d of `12 P'⁻¹`. -/" % i)
    A("def XN%d (w y0 y1 y2 y3 : A) : A := %s" % (i, " + ".join(
        "%s * y%d" % (zw(Nm[i, a], "w"), a) for a in range(4) if Nm[i, a] != 0)))
A("")
A("/-- The cubic in the split coordinates: `Σ φ'_kl mono_kl(y)`. -/")
A("def Cp (w y0 y1 y2 y3 : A) : A :=\n  %s" % " +\n  ".join(
    "%s * (%s)" % (zw(phi[k, l], "w"), lean_B(mono(k, l, ys))) for k in range(4) for l in range(4)))
A("")
A("/-- The linear form `ℓ*` with `C'(P'x) = 432 C(x) + ℓ*(x) Q(x)`. -/")
A("def ellS (w x0 x1 x2 x3 : A) : A := %s" % " + ".join(
    "%s * x%d" % (zw(ellS.monomial_coefficient(v), "w"), i)
    for i, v in enumerate(R.gens()) if ellS.monomial_coefficient(v) != 0))
A("")
XARGS = "x0 x1 x2 x3"
YARGS = "y0 y1 y2 y3"
YofX = " ".join("(Y%d w %s)" % (a, XARGS) for a in range(4))
XofY = " ".join("(XN%d w %s)" % (i, YARGS) for i in range(4))

cof = cofactor(Yf[0] * Yf[3] - Yf[1] * Yf[2] - (4 * W + 8) * Qx)
A("theorem quad_id (w : A) (hw : w ^ 2 = -w - 1) (x0 x1 x2 x3 : A) :")
A("    Y0 w %s * Y3 w %s - Y1 w %s * Y2 w %s = (4 * w + 8) * Qf %s := by" % ((XARGS,) * 5))
A("  simp only [Y0, Y1, Y2, Y3, Qf]")
A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
A("")
cof = cofactor(sub_y(Cpy, Yf) - 432 * Cx - ellx * Qx)
A("theorem cubic_id (w : A) (hw : w ^ 2 = -w - 1) (x0 x1 x2 x3 : A) :")
A("    Cp w %s = 432 * Cf %s + ellS w %s * Qf %s := by" % (YofX, XARGS, XARGS, XARGS))
A("  simp only [Cp, Y0, Y1, Y2, Y3, Cf, ellS, Qf]")
A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
A("")
for i in range(4):
    cof = cofactor(sub_y(XNf[i], Yf) - 12 * xs[i])
    A("theorem XN%d_Y (w : A) (hw : w ^ 2 = -w - 1) (x0 x1 x2 x3 : A) :" % i)
    A("    XN%d w %s = 12 * x%d := by" % (i, YofX, i))
    A("  simp only [XN%d, Y0, Y1, Y2, Y3]" % i)
    A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
    A("")
for a in range(4):
    cof = cofactor(sub_x(Yf[a], XNf) - 12 * ys[a])
    A("theorem Y%d_XN (w : A) (hw : w ^ 2 = -w - 1) (y0 y1 y2 y3 : A) :" % a)
    A("    Y%d w %s = 12 * y%d := by" % (a, XofY, a))
    A("  simp only [Y%d, XN0, XN1, XN2, XN3]" % a)
    A("  linear_combination (%s) * hw" % lean_BW(cof, "w"))
    A("")
A("end generic")
A("")
A("noncomputable section")
A("")
A("/-- `P'` as a complex matrix. -/")
A("def Pm : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(zw(P[a, i], "ω") for i in range(4)) for a in range(4)))
A("")
A("/-- `φ' k l` is the coefficient of `u^k w^l` in `F'`. -/")
A("def phi : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(zw(phi[k, l], "ω") for l in range(4)) for k in range(4)))
A("")
for k in range(4):
    for l in range(4):
        A("theorem phi_%d%d : phi %d %d = %s := rfl" % (k, l, k, l, zw(phi[k, l], "ω")))
PHI = "[" + ", ".join("phi_%d%d" % (k, l) for k in range(4) for l in range(4)) + "]"
A("")
A("/-- On the Segre quadric the cubic `C'` is `F'`. -/")
A("theorem Cp_segre (T W : ℂ) : Cp ω 1 T W (T * W) = evalF phi T W := by")
A("  simp only [Cp, evalF, coeffW, %s]" % PHI[1:-1])
A("  ring")
A("")
A("/-- The branch polynomial of the first ruling. -/")
gstr = " + ".join(
    (num(c) if e == 0 else ("%s * u" % num(c) if e == 1 else "%s * u ^ %d" % (num(c), e)))
    for e, c in enumerate(G))
cofu = [sum(lift(phi[k, l]) * uu**k for k in range(4)) for l in range(4)]
Df = disc3(cofu[3], cofu[2], cofu[1], cofu[0])
cof = cofactor(Df - 108 * sum(c * uu**e for e, c in enumerate(G)))
A("theorem disc_id (u : ℂ) :")
A("    discT phi u = 108 * (%s) := by" % gstr)
A("  simp only [discT, disc3, coeffW, %s]" % PHI[1:-1])
A("  linear_combination (%s) * ω_sq" % lean_BW(cof, "ω"))
A("")
cof = cofactor(disc3(lift(phi[3, 3]), lift(phi[3, 2]), lift(phi[3, 1]), lift(phi[3, 0])) - 108)
A("theorem lead_id : disc3 (phi 3 3) (phi 3 2) (phi 3 1) (phi 3 0) = 108 := by")
A("  simp only [disc3, phi_33, phi_32, phi_31, phi_30]")
A("  linear_combination (%s) * ω_sq" % lean_BW(cof, "ω"))
A("")
A("/-- `φ'` is invertible (`det φ' = −549504`; the cofactors are the rows of the adjugate). -/")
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
    A("    linear_combination %s + (%s) * ω_sq" % (
        " + ".join("%s * h%d" % (zw(adj[j, k], "ω"), k) for k in range(4)), lean_BW(cof, "ω")))
A("  have hd : (%s : ℂ) ≠ 0 := by norm_num" % detphi)
A("  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd,")
A("    (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd⟩")
A("")
A("end")
A("")
A("end %s" % NS)
A("")
out = root / "Paper60/OpusBases/X38/SplitData.lean"
out.write_text("\n".join(L))
print("wrote", out)
print("P' =", P.list())
print("12 P'^-1 =", Nm.list())
print("phi =", phi.list())
print("ellS =", ellS)
print("roots mod %d:" % p, ROOTS, " stab =", stab)
