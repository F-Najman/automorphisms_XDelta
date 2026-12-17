"""Table 1, row 5: the split coordinates of the canonical quadric over ℚ(√−3) and the certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/t1r5/split.py` (Sage's Python). Writes
Paper60/OpusBases/T1R5/SplitData.lean.

The canonical model of X_Δ(26), Δ = {1, 5, 21, 25} (forms.py) is Q = C = 0 with
  Q = x₂² + 3x₃² − 4(x₀² − x₀x₁ + x₁²)
and the primitive cubic C of forms.py. Over K = ℚ(s), s² = −3, the quadric splits:
  Y₀ = x₂ + s x₃, Y₁ = 2x₀ − x₁ + s x₁, Y₂ = 2x₀ − x₁ − s x₁, Y₃ = x₂ − s x₃,   Y₀Y₃ − Y₁Y₂ = Q.
Complex conjugation maps the first ruling coordinate t = Y₁/Y₀ to 1/t̄, so the Möbius change
u = 85 s (1 − t)/(1 + t) makes the branch locus of the first ruling rational; the factor 85
makes the branch polynomial G monic and integral:
  Y'₀ = Y₀ + Y₁,  Y'₁ = 85 s (Y₀ − Y₁),  Y'₂ = Y₂ + Y₃,  Y'₃ = 85 s (Y₂ − Y₃),
  Y'₀Y'₃ − Y'₁Y'₂ = −170 s Q,   u = Y'₁/Y'₀,  w = Y'₂/Y'₀,  uw = Y'₃/Y'₀.
With Y' = P'X and N = ND · P'⁻¹ (entries in ℤ[s]) this script computes

  * φ' (4 × 4 over ℤ[s]): CF · C(P'⁻¹(1, u, w, uw)) = Σ φ'_kl u^k w^l =: F'(u, w);
  * C'(y) = Σ φ'_kl mono_kl(y), mono_kl = y₀^(3−max) y₁^(k−min) y₂^(l−min) y₃^min, and the linear
    form ℓ* with C'(P'x) = CF · C(x) + ℓ*(x) Q(x);
  * disc_w F'(u, ·) = KAPPA · G(u), G ∈ ℤ[u] monic of degree 12 with twelve simple roots;
  * the adjugate of φ' (det φ' is a rational integer);
  * the smallest prime p for which G has twelve distinct roots modulo p permuted by exactly six
    Möbius maps (the bound #Aut ≤ 2 · 6 = 12 of X38.Bidegree.card_le).

Every identity is emitted as a `linear_combination (cofactor) * hw` certificate, where
`hw : w ^ 2 = -3`; the cofactors are exact quotients by w² + 3 computed here.
"""
from pathlib import Path
from itertools import permutations
from sage.all import (QQ, ZZ, GF, NumberField, PolynomialRing, matrix, vector, lcm, gcd,
                      identity_matrix, primes)

root = Path.cwd()
NS = "Paper60.OpusBases.T1R5.Split"

# ---------------------------------------------------------------- arithmetic over K = ℚ(√−3)
Qz = PolynomialRing(QQ, "z")
z = Qz.gen()
K = NumberField(z**2 + 3, "s")
s = K.gen()


def integral(c):
    return all(QQ(t).denominator() == 1 for t in K(c).list())


R = PolynomialRing(K, "x0,x1,x2,x3")
x0, x1, x2, x3 = R.gens()
Q = x2**2 + 3 * x3**2 - 4 * (x0**2 - x0 * x1 + x1**2)
C = (10 * x0**3 + 12 * x0**2 * x1 + 12 * x0 * x1**2 + 10 * x1**3 + 3 * x0**2 * x2 - 3 * x0 * x1 * x2
     + 3 * x1**2 * x2 - 2 * x2**3 + x0**2 * x3 - x0 * x1 * x3 + x1**2 * x3 - 7 * x2**2 * x3
     + 9 * x2 * x3**2 + 6 * x3**3)
# Q and C are those of forms.py (its primitive cubic; checked against the generated Data.lean)
dsrc = (root / "Paper60/OpusBases/T1R5/Data.lean").read_text()
assert ("theorem quad_check : ∀ n : Fin 64, -4 * jq 0 0 n + 4 * jq 0 1 n - 4 * jq 1 1 n + jq 2 2 n"
        " + 3 * jq 3 3 n = 0") in dsrc
Ys = [x2 + s * x3, 2 * x0 - x1 + s * x1, 2 * x0 - x1 - s * x1, x2 - s * x3]
assert Ys[0] * Ys[3] - Ys[1] * Ys[2] == Q
M85 = 85
Yp = [Ys[0] + Ys[1], M85 * s * (Ys[0] - Ys[1]), Ys[2] + Ys[3], M85 * s * (Ys[2] - Ys[3])]
QC = -2 * M85 * s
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
KAPPA = D.leading_coefficient()
assert KAPPA in QQ and KAPPA != 0
KAPPA = ZZ(KAPPA)
assert all(QQ(c) / KAPPA in ZZ for c in D.list())
G = [ZZ(QQ(c) / KAPPA) for c in D.list()]
assert len(G) == 13 and G[12] == 1
assert D == KAPPA * KT(G)
assert disc3(phi[3, 3], phi[3, 2], phi[3, 1], phi[3, 0]) == KAPPA
assert PolynomialRing(QQ, "T")(G).is_squarefree()


def cross(a, b, c, zz):
    return (zz - a) * (b - c) / ((zz - c) * (b - a))


def key(Rl, t):
    return sorted(int(cross(t[0], t[1], t[2], zz)) for zz in Rl if zz not in t)


p, ROOTS, stab = None, None, None
for pp in primes(11, 10000):
    Fp = GF(pp)
    rts = PolynomialRing(Fp, "X")(G).roots()
    if len(rts) == 12 and all(m == 1 for _, m in rts):
        Rl = sorted(r for r, _ in rts)
        k0 = key(Rl, (Rl[0], Rl[1], Rl[2]))
        st = sum(1 for t in permutations(Rl, 3) if key(Rl, t) == k0)
        if st == 6:
            p, ROOTS, stab = pp, [int(r) for r in Rl], st
            break
assert p is not None

# ---------------------------------------------------------------- formal s and Lean printing
# Formal ring ℚ[x0..x3, y0..y3, v0..v3, u][W]; cofactors are quotients by W² + 3.
names = ["x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3", "v0", "v1", "v2", "v3", "u"]
B = PolynomialRing(QQ, names)
BW = PolynomialRing(B, "W")
W = BW.gen()
gens = dict(zip(names, B.gens()))
MOD = W**2 + 3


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
A("/-! Generated by certificates/opusbases/t1r5/split.py. The split coordinates `Y' = P'X` of the")
A("canonical quadric of `X_Δ(26)` (Table 1, row 5) over `ℚ(√−3)`, the bidegree-`(3,3)` equation")
A("`φ'`, and their certificates. `w` stands for an element with `w² = −3`; `σ` is `i√3`. -/")
A("")
A("namespace %s" % NS)
A("")
A("open Paper60.OpusBases.Genus4")
A("")
A("set_option maxHeartbeats 4000000")
A("set_option linter.unusedVariables false")
A("set_option linter.unusedSimpArgs false")
A("")
A("/-- `σ = √−3`. -/")
A("noncomputable def σ : ℂ := Complex.I * (Real.sqrt 3 : ℂ)")
A("")
A("theorem σ_sq : σ ^ 2 = -3 := by")
A("  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by")
A("    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num")
A("  unfold σ")
A("  linear_combination (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 * Complex.I_sq - h3")
A("")
A("theorem σ_ne : σ ≠ 0 := by")
A("  intro h")
A("  have := σ_sq")
A("  rw [h] at this")
A("  norm_num at this")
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
HW = "(hw : w ^ 2 = -3)"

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
out = root / "Paper60/OpusBases/T1R5/SplitData.lean"
out.write_text("\n".join(L))
print("wrote", out)
print("P' =", P.list())
print("ND =", ND, " CF =", CF, " QC =", QC, " KAPPA =", KAPPA, " det phi =", detphi)
print("ND P'^-1 =", Nm.list())
print("phi =", phi.list())
print("ellS =", ellS)
print("g =", G)
print("roots mod %d:" % p, ROOTS, " stab =", stab)
