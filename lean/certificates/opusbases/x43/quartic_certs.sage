"""X_0(43): algebra certificates for the automorphisms of the plane quartic

    F = z^4 + z^2 q2(x, y) + q4(x, y),
    q2 = 2 x^2 + 8 x y + 16 y^2,   q4 = -3 x^4 + 8 x^3 y + 16 x^2 y^2 + 48 x y^3 + 64 y^4

(the model F43 of explore-shift8/planequartics with (x0, x1, x2) = (z, x, y)).

Run from the Lean project root:

    sage certificates/opusbases/x43/quartic_certs.sage

It writes Paper60/OpusBases/X43/QuarticCert.lean.  Everything in that file is checked by the Lean
kernel (`ring`, `linear_combination`); this script only searches for the cofactors.

Mathematics.  Let A in GL_3(C) with F(A x) = lam F(x), with columns U, V, P.  F is even in z, so
F(xU + yV + zP) = F(xU + yV - zP), and comparing the coefficients of z and z^3 gives, with
l = U x V (so l.P = det A != 0),

    (I)   P . grad F(l x e) = 0   for all e,
    (II)  grad F(P) x l = 0.

By (II) and l.P != 0, g = grad F(P) is a multiple of l, and (I) is homogeneous of degree 3 in l,
so (I) also holds with l replaced by g:  P . grad F(g x e) = 0 for all e  (the polar cubic of P
contains the polar line of P).  These ten forms of degree 10 in P (e running over ten points)
generate an ideal whose saturation is (p0, p1); the certificates `centre_cert` show

    p0^15 = p1^15 = 0,

so P is a multiple of e3 = (0, 0, 1): the only involutive homology preserving F is
diag(1, 1, -1).  The block certificates show that q2(a x + b y, g x + d y) = c^2 q2(x, y) and
q4(a x + b y, g x + d y) = c^4 q4(x, y) force c^6 b = c^6 g = 0.  The script also checks the
classical facts behind this route (F is smooth; the ideal has no other component), which are not
needed by the Lean proof.
"""
import itertools, os

# ----------------------------------------------------------------------------------------------
# ideal membership by linear algebra on a Macaulay matrix

def find_cert(R, gens, target, shifts):
    """cofactors c_i (combinations of the monomials shifts(i)) with sum c_i g_i = target."""
    cols = []; entries = {}; rows = {}
    def rowidx(m):
        if m not in rows: rows[m] = len(rows)
        return rows[m]
    for gi, g in enumerate(gens):
        if g == 0: continue
        for m in shifts(gi):
            j = len(cols); cols.append((gi, m))
            mg = m * g
            for mon, c in zip(mg.monomials(), mg.coefficients()):
                entries[(rowidx(mon), j)] = c
    for mon in target.monomials(): rowidx(mon)
    A = matrix(QQ, len(rows), len(cols), entries, sparse=True)
    b = vector(QQ, len(rows))
    for mon, c in zip(target.monomials(), target.coefficients()): b[rows[mon]] = c
    try:
        sol = A.solve_right(b)
    except ValueError:
        return None
    co = [R(0) for _ in gens]
    for j, (gi, m) in enumerate(cols):
        if sol[j] != 0: co[gi] += sol[j] * m
    assert sum(c * g for c, g in zip(co, gens)) == target
    return co

def cert_size(co):
    return sum(len(c.monomials()) for c in co), max([c.degree() for c in co if c != 0] + [-1])

# ----------------------------------------------------------------------------------------------
# Lean printing

def lean_coeff(c):
    c = QQ(c)
    if c.denominator() == 1:
        return str(abs(c.numerator()))
    return f"({abs(c.numerator())}/{c.denominator()})"

def lean_poly(f, names):
    """A polynomial as a Lean expression; names[i] is the Lean name of the i-th variable."""
    if f == 0:
        return "0"
    out = []
    for e, c in sorted(f.dict().items(), reverse=True):
        if not isinstance(e, (tuple, list)) and not hasattr(e, '__iter__'):
            e = (e,)
        fac = []
        for i, k in enumerate(e):
            if k == 1: fac.append(names[i])
            elif k > 1: fac.append(f"{names[i]} ^ {k}")
        cs = lean_coeff(c)
        if not fac: term = cs
        elif abs(c) == 1: term = " * ".join(fac)
        else: term = cs + " * " + " * ".join(fac)
        out.append(("-" if c < 0 else "+", term))
    s = ""
    for k, (sg, term) in enumerate(out):
        if k == 0: s += ("-" if sg == "-" else "") + term
        else: s += f" {sg} {term}"
    return s

def lincomb(co, hyps, names):
    parts = [f"({lean_poly(c, names)}) * {h}" for c, h in zip(co, hyps) if c != 0]
    return "linear_combination " + " + ".join(parts)

def wrap(s, width=100, indent="    "):
    """break a long Lean line at spaces"""
    lead = s[:len(s) - len(s.lstrip(" "))]
    lines = []; cur = ""
    for w in s.lstrip(" ").split(" "):
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur); cur = indent + w
        else:
            cur = lead + w if not cur else cur + " " + w
    lines.append(cur)
    return "\n".join(lines)

# ----------------------------------------------------------------------------------------------
# the quartic

def q2(x, y): return 2*x^2 + 8*x*y + 16*y^2
def q4(x, y): return -3*x^4 + 8*x^3*y + 16*x^2*y^2 + 48*x*y^3 + 64*y^4
def F(x, y, z): return z^4 + z^2 * q2(x, y) + q4(x, y)
def gF(x, y, z):
    return (-12*x^3 + 24*x^2*y + 32*x*y^2 + 48*y^3 + 4*x*z^2 + 8*y*z^2,
            8*x^3 + 32*x^2*y + 144*x*y^2 + 256*y^3 + 8*x*z^2 + 32*y*z^2,
            4*z^3 + 4*x^2*z + 16*x*y*z + 32*y^2*z)
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

Rx = PolynomialRing(QQ, 'x,y,z'); x, y, z = Rx.gens()
assert gF(x, y, z) == tuple(F(x, y, z).derivative(v) for v in (x, y, z))
assert Rx.ideal(list(gF(x, y, z))).dimension() == 0       # only the origin: F is smooth
# the model F43 of explore-shift8/planequartics
R43 = PolynomialRing(QQ, 'x0,x1,x2'); X0, X1, X2 = R43.gens()
F43 = (X0^4 + 2*X0^2*X1^2 - 3*X1^4 + 8*X0^2*X1*X2 + 8*X1^3*X2 + 16*X0^2*X2^2 + 16*X1^2*X2^2
       + 48*X1*X2^3 + 64*X2^4)
assert F(x, y, z) == F43(z, x, y)
# diag(1, 1, -1) is a homology preserving F, with centre e3 and axis z = 0
assert F(x, y, -z) == F(x, y, z)
print("smoothness, model and the homology diag(1, 1, -1): ok")

# ----------------------------------------------------------------------------------------------
# expansion of F(A x)

EXPS = [(4,0,0),(3,1,0),(3,0,1),(2,2,0),(2,1,1),(2,0,2),(1,3,0),(1,2,1),(1,1,2),(1,0,3),
        (0,4,0),(0,3,1),(0,2,2),(0,1,3),(0,0,4)]
RA = PolynomialRing(QQ, [f"a{i}{j}" for i in range(3) for j in range(3)])
Anames = [f"A {i} {j}" for i in range(3) for j in range(3)]
RAx = PolynomialRing(RA, 'x,y,z'); xx, yy, zz = RAx.gens()
Am = matrix(RA, 3, 3, RA.gens())
FA = F(*[Am[i,0]*xx + Am[i,1]*yy + Am[i,2]*zz for i in range(3)])
cf = [FA.monomial_coefficient(xx^a*yy^b*zz^c) for (a, b, c) in EXPS]
assert sum(cf[m] * xx^a*yy^b*zz^c for m, (a, b, c) in enumerate(EXPS)) == FA

def mono(a, b, c, vs=("x", "y", "z")):
    fac = [f"{v} ^ {k}" if k > 1 else v for v, k in zip(vs, (a, b, c)) if k > 0]
    return " * ".join(fac)

# ----------------------------------------------------------------------------------------------
# the centre certificate

R = PolynomialRing(QQ, 'p0,p1,p2', order='degrevlex'); p0, p1, p2 = R.gens()
PN = ["p0", "p1", "p2"]
Pv = (p0, p1, p2)
gP = gF(*Pv)
PTS = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(1,1,1)]
HYP = [f"e{k}" for k in range(len(PTS))]
cgens = []
for e in PTS:
    w = cross(gP, e); gw = gF(*w)
    cgens.append(sum(Pv[i] * gw[i] for i in range(3)))
assert all(h.is_homogeneous() and h.degree() == 10 for h in cgens)
I = R.ideal(cgens)
assert I.saturation(R.ideal(F(*Pv)))[0] == R.ideal([p0, p1])
primes = [Pp for Q, Pp in I.complete_primary_decomposition()]
assert sorted(primes, key=lambda J: len(J.gens())) == [R.ideal([p0, p1]), R.ideal([p0, p1, p2])]
print("centre ideal: components (p0, p1) and the irrelevant ideal: ok")
KC = 15
ccos = []
for T in [p0^KC, p1^KC]:
    co = find_cert(R, cgens, T, lambda gi: list(R.monomials_of_degree(KC - 10)))
    assert co is not None, T
    print("   centre target", T, "size", cert_size(co))
    ccos.append(lincomb(co, HYP, PN))

# ----------------------------------------------------------------------------------------------
# block certificates

S = PolynomialRing(QQ, 'a,b,g,d,c', order='degrevlex'); a, b, g, d, c = S.gens()
SN = ["a", "b", "g", "d", "c"]
B2 = [(1,0),(0,1),(1,1)]
B4 = [(1,0),(0,1),(1,1),(1,-1),(2,1)]
bgens = ([q2(a*u + b*v, g*u + d*v) - c^2 * q2(u, v) for (u, v) in B2] +
         [q4(a*u + b*v, g*u + d*v) - c^4 * q4(u, v) for (u, v) in B4])
BH = [f"f{k}" for k in range(len(B2))] + [f"h{k}" for k in range(len(B4))]
J = S.ideal(bgens)
bprimes = sorted([Pp for Q, Pp in J.complete_primary_decomposition()], key=lambda K: str(K.gens()))
assert set(bprimes) == {S.ideal([a - c, b, g, d - c]), S.ideal([a + c, b, g, d + c]),
                        S.ideal([a, b, g, d, c])}
print("block ideal: components B = c, B = -c and the origin: ok")
KB = 6
bcos = []
for T in [c^KB * b, c^KB * g]:
    co = find_cert(S, bgens, T, lambda gi: list(S.monomials_of_degree(KB + 1 - bgens[gi].degree())))
    assert co is not None
    print("   block target", T, "size", cert_size(co))
    bcos.append(lincomb(co, BH, SN))

# ----------------------------------------------------------------------------------------------
# the Lean file

L = []
L.append("""import Mathlib

/-! Generated by certificates/opusbases/x43/quartic_certs.sage. The plane quartic
`F = z⁴ + z²·q₂(x, y) + q₄(x, y)` of `X₀(43)`, `q₂ = 2x² + 8xy + 16y²`,
`q₄ = −3x⁴ + 8x³y + 16x²y² + 48xy³ + 64y⁴`:

* `Fq_expand`: the fifteen coefficients `cf m A` of `F(A·(x, y, z))`;
* `centre_cert`: if the polar cubic `P · ∇F(w)` of `P` vanishes on the polar line
  `∇F(P) · w = 0` of `P`, then `p₀¹⁵ = p₁¹⁵ = 0`, i.e. `P` is a multiple of `e₃`;
* `block`: if `q₂(ax + by, gx + dy) = c²q₂(x, y)` and `q₄(ax + by, gx + dy) = c⁴q₄(x, y)`, then
  `c⁶b = c⁶g = 0`.

The cofactors were found by linear algebra in Sage; the kernel checks the polynomial identities. -/

namespace Paper60.OpusBases.X43

/-- The plane quartic of `X₀(43)`. -/
def Fq {R : Type*} [CommRing R] (x y z : R) : R :=
  -3 * x ^ 4 + 8 * x ^ 3 * y + 16 * x ^ 2 * y ^ 2 + 2 * x ^ 2 * z ^ 2 + 48 * x * y ^ 3 +
    8 * x * y * z ^ 2 + 64 * y ^ 4 + 16 * y ^ 2 * z ^ 2 + z ^ 4

/-- The binary quadratic `q₂`. -/
def Q2 {R : Type*} [CommRing R] (x y : R) : R := 2 * x ^ 2 + 8 * x * y + 16 * y ^ 2

/-- The binary quartic `q₄`. -/
def Q4 {R : Type*} [CommRing R] (x y : R) : R :=
  -3 * x ^ 4 + 8 * x ^ 3 * y + 16 * x ^ 2 * y ^ 2 + 48 * x * y ^ 3 + 64 * y ^ 4

theorem Fq_eq {R : Type*} [CommRing R] (x y z : R) : Fq x y z = z ^ 4 + z ^ 2 * Q2 x y + Q4 x y := by
  simp only [Fq, Q2, Q4]
  ring

/-- `∂F/∂x`. -/
def gF0 {R : Type*} [CommRing R] (x y z : R) : R :=
  -12 * x ^ 3 + 24 * x ^ 2 * y + 32 * x * y ^ 2 + 48 * y ^ 3 + 4 * x * z ^ 2 + 8 * y * z ^ 2
/-- `∂F/∂y`. -/
def gF1 {R : Type*} [CommRing R] (x y z : R) : R :=
  8 * x ^ 3 + 32 * x ^ 2 * y + 144 * x * y ^ 2 + 256 * y ^ 3 + 8 * x * z ^ 2 + 32 * y * z ^ 2
/-- `∂F/∂z`. -/
def gF2 {R : Type*} [CommRing R] (x y z : R) : R :=
  4 * z ^ 3 + 4 * x ^ 2 * z + 16 * x * y * z + 32 * y ^ 2 * z

/-- `P · ∇F(ℓ × e)`. -/
def GI {R : Type*} [CommRing R] (l0 l1 l2 p0 p1 p2 e0 e1 e2 : R) : R :=
  p0 * gF0 (l1 * e2 - l2 * e1) (l2 * e0 - l0 * e2) (l0 * e1 - l1 * e0) +
    p1 * gF1 (l1 * e2 - l2 * e1) (l2 * e0 - l0 * e2) (l0 * e1 - l1 * e0) +
    p2 * gF2 (l1 * e2 - l2 * e1) (l2 * e0 - l0 * e2) (l0 * e1 - l1 * e0)

section Expand
variable {R : Type*} [CommRing R]
""")
for m, (ea, eb, ec) in enumerate(EXPS):
    L.append(f"/-- The coefficient of `{mono(ea, eb, ec)}` in `F(A·(x, y, z))`. -/")
    L.append(wrap(f"def cf{m} (A : Matrix (Fin 3) (Fin 3) R) : R := {lean_poly(cf[m], Anames)}"))
    L.append("")
rhs = " + ".join(f"cf{m} A * ({mono(*e)})" for m, e in enumerate(EXPS))
L.append("set_option maxHeartbeats 2000000 in")
L.append("theorem Fq_expand (A : Matrix (Fin 3) (Fin 3) R) (x y z : R) :")
L.append("    Fq (A 0 0 * x + A 0 1 * y + A 0 2 * z) (A 1 0 * x + A 1 1 * y + A 1 2 * z)")
L.append("      (A 2 0 * x + A 2 1 * y + A 2 2 * z) =")
L.append(wrap("      " + rhs, indent="        ") + " := by")
L.append("  simp only [Fq, " + ", ".join(f"cf{m}" for m in range(15)) + "]")
L.append("  ring")
L.append("")
L.append("end Expand")
L.append("")

L.append("set_option maxHeartbeats 4000000 in")
L.append("/-- **The centre certificate.** If the polar cubic of `P` vanishes on the polar line of `P`,")
L.append("then `p₀¹⁵ = p₁¹⁵ = 0`. -/")
L.append("theorem centre_cert (p0 p1 p2 : ℂ)")
L.append("    (h : ∀ e0 e1 e2 : ℂ,")
L.append("      GI (gF0 p0 p1 p2) (gF1 p0 p1 p2) (gF2 p0 p1 p2) p0 p1 p2 e0 e1 e2 = 0) :")
L.append(f"    p0 ^ {KC} = 0 ∧ p1 ^ {KC} = 0 := by")
for k, e in enumerate(PTS):
    L.append(f"  have e{k} := h ({e[0]}) ({e[1]}) ({e[2]})")
L.append("  simp only [GI, gF0, gF1, gF2] at " + " ".join(HYP))
L.append("  refine ⟨?_, ?_⟩")
for pc in ccos:
    L.append(wrap("  · " + pc, indent="      "))
L.append("")

L.append("set_option maxHeartbeats 4000000 in")
L.append("/-- **The block certificate.** -/")
L.append("theorem block (a b g d c : ℂ)")
L.append("    (h2 : ∀ x y : ℂ, Q2 (a * x + b * y) (g * x + d * y) = c ^ 2 * Q2 x y)")
L.append("    (h4 : ∀ x y : ℂ, Q4 (a * x + b * y) (g * x + d * y) = c ^ 4 * Q4 x y) :")
L.append(f"    c ^ {KB} * b = 0 ∧ c ^ {KB} * g = 0 := by")
for k, e in enumerate(B2):
    L.append(f"  have f{k} := h2 ({e[0]}) ({e[1]})")
for k, e in enumerate(B4):
    L.append(f"  have h{k} := h4 ({e[0]}) ({e[1]})")
L.append("  simp only [Q2, Q4] at " + " ".join(BH))
L.append("  refine ⟨?_, ?_⟩")
for pc in bcos:
    L.append(wrap("  · " + pc, indent="      "))
L.append("")
L.append("end Paper60.OpusBases.X43")

out = "Paper60/OpusBases/X43/QuarticCert.lean"
if not os.path.isdir(os.path.dirname(out)):
    out = "QuarticCert.lean"
with open(out, "w") as fh:
    fh.write("\n".join(L) + "\n")
print("wrote", out)
