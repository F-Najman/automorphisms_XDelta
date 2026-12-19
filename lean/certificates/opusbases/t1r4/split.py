"""Table 1, row 4: the split coordinates of the canonical quadric over ℚ and the certificates.

Run from lean/ with `python3 -I -B certificates/opusbases/t1r4/split.py` (Sage's Python). Writes
Paper60/OpusBases/T1R4/SplitData.lean.

The canonical model of X_Δ(26) (forms.py) is Q = C = 0 with Q = x₀² + x₁² − x₂² − x₃². The quadric
splits over ℚ: Y₀ = x₀ − x₂, Y₁ = x₃ − x₁, Y₂ = x₃ + x₁, Y₃ = x₀ + x₂, Y₀Y₃ − Y₁Y₂ = Q. In the
first ruling coordinate t = Y₁/Y₀ the branch locus contains t = ∞; the Möbius change
u = 21/(t − 1) moves it to u = 0 and makes the branch polynomial monic:
  Y'₀ = Y₁ − Y₀,  Y'₁ = 21Y₀,  Y'₂ = Y₃ − Y₂,  Y'₃ = 21Y₂,   Y'₀Y'₃ − Y'₁Y'₂ = −21Q,
  u = Y'₁/Y'₀,  w = Y'₂/Y'₀,  uw = Y'₃/Y'₀.
With Y' = P'X and N = ND · P'⁻¹ this script computes

  * φ' (4 × 4 over ℤ): CF · C(P'⁻¹(1, u, w, uw)) = Σ φ'_kl u^k w^l =: F'(u, w);
  * C'(y) = Σ φ'_kl mono_kl(y), mono_kl = y₀^(3−max) y₁^(k−min) y₂^(l−min) y₃^min, and the linear
    form ℓ* with C'(P'x) = CF · C(x) + ℓ*(x) Q(x);
  * disc_w F'(u, ·) = KAPPA · A(u) · B(u)², A, B ∈ ℤ[u] monic of degree four (the simple and
    the total branch points), and the branch polynomial G = A·B of degree eight;
  * the adjugate of φ' (det φ' ≠ 0);
  * the smallest prime p for which G has eight distinct roots modulo p permuted by exactly four
    Möbius maps (the bound #Aut ≤ 2 · 4 = 8 of X38.Bidegree.card_le).
"""
from itertools import permutations
from pathlib import Path
from sage.all import (QQ, ZZ, GF, PolynomialRing, matrix, vector, lcm, gcd, identity_matrix,
                      primes)

root = Path.cwd()
NS = "Paper60.OpusBases.T1R4.Split"

R = PolynomialRing(QQ, "x0,x1,x2,x3")
x0, x1, x2, x3 = R.gens()
Q = x0**2 + x1**2 - x2**2 - x3**2
C = (x0**3 + x1**3 - x0 * x2**2 + 2 * x1 * x2**2 - 2 * x0 * x2 * x3 + 2 * x1 * x2 * x3
     + 2 * x0 * x3**2 - x1 * x3**2)
src = (root / "certificates/opusbases/t1r4/forms.py").read_text()
assert "Qp = Xg[0]**2 + Xg[1]**2 - Xg[2]**2 - Xg[3]**2" in src
Ys = [x0 - x2, x3 - x1, x3 + x1, x0 + x2]
assert Ys[0] * Ys[3] - Ys[1] * Ys[2] == Q
M21 = 21
Yp = [Ys[1] - Ys[0], M21 * Ys[0], Ys[3] - Ys[2], M21 * Ys[2]]
QC = -M21
assert Yp[0] * Yp[3] - Yp[1] * Yp[2] == QC * Q
P = matrix(QQ, [[y.monomial_coefficient(v) for v in R.gens()] for y in Yp])
assert all(c in ZZ for c in P.list())
Pinv = P.inverse()
ND = lcm([QQ(c).denominator() for c in Pinv.list()])
Nm = ND * Pinv
assert all(c in ZZ for c in Nm.list())

S = PolynomialRing(QQ, "u,w")
u, w = S.gens()
Xp = Pinv * vector(S, [1, u, w, u * w])
assert Q(*Xp) == 0
F0 = C(*Xp)
CF = lcm([QQ(c).denominator() for c in F0.coefficients()])
F = CF * F0
assert gcd([ZZ(c) for c in F.coefficients()] + [CF]) == 1
phi = matrix(QQ, 4, 4, lambda k, l: F.coefficient({u: k, w: l}))
assert all(c in ZZ for c in phi.list())
assert F == sum(phi[k, l] * u**k * w**l for k in range(4) for l in range(4))
detphi = ZZ(phi.det())
assert detphi != 0
adj = phi.adjugate()
assert adj * phi == detphi * identity_matrix(QQ, 4)


def mono(k, l, ys):
    m = min(k, l)
    return ys[0]**(3 - max(k, l)) * ys[1]**(k - m) * ys[2]**(l - m) * ys[3]**m


Cprime_at_Px = sum(phi[k, l] * mono(k, l, Yp) for k in range(4) for l in range(4))
ellS, rem = (Cprime_at_Px - CF * C).quo_rem(Q)
assert rem == 0 and ellS.degree() == 1

KT = PolynomialRing(QQ, "T")
T = KT.gen()


def disc3(a, b, c, d):
    return b**2 * c**2 - 4 * a * c**3 - 4 * b**3 * d - 27 * a**2 * d**2 + 18 * a * b * c * d


co = [sum(phi[k, l] * T**k for k in range(4)) for l in range(4)]
D = disc3(co[3], co[2], co[1], co[0])
assert D.degree() == 12
fac = D.factor()
KAPPA = ZZ(fac.unit())
Apol, Bpol = KT(1), KT(1)
for f, e in fac:
    assert f.is_monic() and all(c in ZZ for c in f.list())
    if e == 1:
        Apol *= f
    elif e == 2:
        Bpol *= f
    else:
        raise ValueError(e)
assert D == KAPPA * Apol * Bpol**2 and Apol.degree() == 4 and Bpol.degree() == 4
G = Apol * Bpol
assert disc3(phi[3, 3], phi[3, 2], phi[3, 1], phi[3, 0]) == KAPPA


def cross(a, b, c, zz):
    return (zz - a) * (b - c) / ((zz - c) * (b - a))


def stab_count(Rl):
    def key(t):
        return sorted(int(cross(t[0], t[1], t[2], zz)) for zz in Rl if zz not in t)
    k0 = key((Rl[0], Rl[1], Rl[2]))
    return sum(1 for t in permutations(Rl, 3) if key(t) == k0)


PR = None
for p in primes(11, 10000):
    Fp = GF(p)
    rts = G.change_ring(Fp).roots()
    if len(rts) == 8 and all(m == 1 for _, m in rts):
        Rl = sorted(r for r, _ in rts)
        if stab_count(Rl) == 4:
            PR = (p, [int(r) for r in Rl])
            break
assert PR is not None
p, ROOTS = PR

# ---------------------------------------------------------------- Lean printing
names = ["x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3"]
B = PolynomialRing(QQ, names)
gens = dict(zip(names, B.gens()))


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
        fac_ = []
        for v, e in zip(names, m.degrees()):
            if e == 1:
                fac_.append(v)
            elif e > 1:
                fac_.append("%s ^ %d" % (v, e))
        if not fac_:
            out.append(num(c))
        elif c == 1:
            out.append(" * ".join(fac_))
        else:
            out.append(num(c) + " * " + " * ".join(fac_))
    return " + ".join(out)


xsB = [gens["x%d" % i] for i in range(4)]
ysB = [gens["y%d" % i] for i in range(4)]


def upoly(f):
    return " + ".join((num(c) if e == 0 else ("%s * u" % num(c) if e == 1 else "%s * u ^ %d" %
                       (num(c), e))) for e, c in enumerate(f.list()) if c != 0)


L = []
A = L.append
A("import Paper60.OpusBases.Genus4.Disc")
A("")
A("/-! Generated by certificates/opusbases/t1r4/split.py. The split coordinates `Y' = P'X` of the")
A("canonical quadric of `X_Δ(26)` (Table 1, row 4) over `ℚ`, the bidegree-`(3,3)` equation `φ'`,")
A("and their certificates. -/")
A("")
A("namespace %s" % NS)
A("")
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
A("/-- The canonical quadric. -/")
A("def Qf (x0 x1 x2 x3 : A) : A := %s" % lean_B(Q(*xsB)))
A("")
A("/-- The canonical cubic. -/")
A("def Cf (x0 x1 x2 x3 : A) : A :=\n  %s" % lean_B(C(*xsB)))
A("")
for a in range(4):
    A("/-- Row %d of `P'`: the split coordinate `Y'_%d`. -/" % (a, a))
    A("def Y%d (x0 x1 x2 x3 : A) : A := %s" % (a, " + ".join(
        "%s * x%d" % (num(P[a, i]), i) for i in range(4) if P[a, i] != 0)))
A("")
for i in range(4):
    A("/-- Row %d of `%d P'⁻¹`. -/" % (i, ND))
    A("def XN%d (y0 y1 y2 y3 : A) : A := %s" % (i, " + ".join(
        "%s * y%d" % (num(Nm[i, a]), a) for a in range(4) if Nm[i, a] != 0)))
A("")
A("/-- The cubic in the split coordinates: `Σ φ'_kl mono_kl(y)`. -/")
A("def Cp (y0 y1 y2 y3 : A) : A :=\n  %s" % " +\n  ".join(
    "%s * (%s)" % (num(phi[k, l]), lean_B(mono(k, l, ysB))) for k in range(4) for l in range(4)
    if phi[k, l] != 0))
A("")
A("/-- The linear form `ℓ*` with `C'(P'x) = %d C(x) + ℓ*(x) Q(x)`. -/" % CF)
A("def ellS (x0 x1 x2 x3 : A) : A := %s" % " + ".join(
    "%s * x%d" % (num(ellS.monomial_coefficient(v)), i)
    for i, v in enumerate(R.gens()) if ellS.monomial_coefficient(v) != 0))
A("")
XARGS = "x0 x1 x2 x3"
YARGS = "y0 y1 y2 y3"
YofX = " ".join("(Y%d %s)" % (a, XARGS) for a in range(4))
XofY = " ".join("(XN%d %s)" % (i, YARGS) for i in range(4))
A("theorem quad_id (x0 x1 x2 x3 : A) :")
A("    Y0 %s * Y3 %s - Y1 %s * Y2 %s = %s * Qf %s := by" % (XARGS, XARGS, XARGS, XARGS, num(QC), XARGS))
A("  simp only [Y0, Y1, Y2, Y3, Qf]")
A("  ring")
A("")
A("theorem cubic_id (x0 x1 x2 x3 : A) :")
A("    Cp %s = %d * Cf %s + ellS %s * Qf %s := by" % (YofX, CF, XARGS, XARGS, XARGS))
A("  simp only [Cp, Y0, Y1, Y2, Y3, Cf, ellS, Qf]")
A("  ring")
A("")
for i in range(4):
    A("theorem XN%d_Y (x0 x1 x2 x3 : A) : XN%d %s = %d * x%d := by" % (i, i, YofX, ND, i))
    A("  simp only [XN%d, Y0, Y1, Y2, Y3]" % i)
    A("  ring")
    A("")
for a in range(4):
    A("theorem Y%d_XN (y0 y1 y2 y3 : A) : Y%d %s = %d * y%d := by" % (a, a, XofY, ND, a))
    A("  simp only [Y%d, XN0, XN1, XN2, XN3]" % a)
    A("  ring")
    A("")
A("end generic")
A("")
A("noncomputable section")
A("")
A("/-- `P'` as a complex matrix. -/")
A("def Pm : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(num(P[a, i]) for i in range(4)) for a in range(4)))
A("")
A("/-- `φ' k l` is the coefficient of `u^k w^l` in `F'`. -/")
A("def phi : Fin 4 → Fin 4 → ℂ :=\n  ![%s]" % ",\n    ".join(
    "![%s]" % ", ".join(num(phi[k, l]) for l in range(4)) for k in range(4)))
A("")
for k in range(4):
    for l in range(4):
        A("theorem phi_%d%d : phi %d %d = %s := rfl" % (k, l, k, l, num(phi[k, l])))
PHI = ", ".join("phi_%d%d" % (k, l) for k in range(4) for l in range(4))
A("")
A("/-- On the Segre quadric the cubic `C'` is `F'`. -/")
A("theorem Cp_segre (T W : ℂ) : Cp 1 T W (T * W) = evalF phi T W := by")
A("  simp only [Cp, evalF, coeffW, %s]" % PHI)
A("  ring")
A("")
A("/-- The branch polynomial of the first ruling: `disc_w F'(u, ·) = KAPPA · A(u) · B(u)²`. -/")
A("theorem disc_id (u : ℂ) :")
A("    discT phi u = %s * (%s) * (%s) ^ 2 := by" % (num(KAPPA), upoly(Apol), upoly(Bpol)))
A("  simp only [discT, disc3, coeffW, %s]" % PHI)
A("  ring")
A("")
A("theorem lead_id : disc3 (phi 3 3) (phi 3 2) (phi 3 1) (phi 3 0) = %s := by" % num(KAPPA))
A("  simp only [disc3, phi_33, phi_32, phi_31, phi_30]")
A("  norm_num")
A("")
A("/-- `φ'` is invertible (`det φ' = %d`; the cofactors are the rows of the adjugate). -/" % detphi)
A("theorem phi_ker (v0 v1 v2 v3 : ℂ)")
for k in range(4):
    A("    (h%d : phi %d 0 * v0 + phi %d 1 * v1 + phi %d 2 * v2 + phi %d 3 * v3 = 0)%s"
      % (k, k, k, k, k, " :" if k == 3 else ""))
A("    v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by")
A("  simp only [%s] at h0 h1 h2 h3" % PHI)
for j in range(4):
    A("  have e%d : (%s : ℂ) * v%d = 0 := by" % (j, detphi, j))
    A("    linear_combination %s" % " + ".join(
        "%s * h%d" % (num(adj[j, k]), k) for k in range(4) if adj[j, k] != 0))
A("  have hd : (%s : ℂ) ≠ 0 := by norm_num" % detphi)
A("  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd,")
A("    (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd⟩")
A("")
A("end")
A("")
A("end %s" % NS)
A("")
out = root / "Paper60/OpusBases/T1R4/SplitData.lean"
out.write_text("\n".join(L))
print("P' =", P.list(), " ND =", ND, " CF =", CF, " QC =", QC, " KAPPA =", KAPPA, " det =", detphi)
print("phi =", phi.list())
print("A =", Apol, "; B =", Bpol)
print("G =", G.list())
print("p =", p, " roots =", ROOTS)
