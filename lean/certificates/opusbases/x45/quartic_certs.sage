"""X_0(45): algebra certificates for the automorphisms of the plane quartic

    F = x^4 - 21 x^2 y^2 + 9 y^4 + 7 x^2 z^2 + 3 y^2 z^2 + z^4.

Run from the Lean project root:

    sage certificates/opusbases/x45/quartic_certs.sage

It writes Paper60/OpusBases/X45/QuarticCert.lean.  Everything in that file is checked by the Lean
kernel (`ring`, `linear_combination`); this script only searches for the cofactors.

Mathematics.  Let A in GL_3(C) with F(A x) = lam F(x), with columns U, V, P.  F is even in z, so
F(xU + yV + zP) = F(xU + yV - zP), and comparing the coefficients of z and z^3 gives, with
l = U x V (so l.P = det A != 0),

    (I)   P . grad F(l x e) = 0   for all e,
    (II)  grad F(P) x l = 0.

The certificates below are bihomogeneous ideal memberships in Q[l, P] (found by linear algebra on
Macaulay matrices) which show

    chart 1 (l0 != 0):            p1 (p2^2 - p0^2) = p2 (p2^2 - p0^2) = 3 p1^2 + p2^2 = 0,
    chart 2 (l0 = 0, l1 != 0):    p0 = 0, p2 (p2^2 + 3 p1^2) = 0,
    chart 3 (l0 = l1 = 0):        p0 = p1 = 0,

so that P is proportional to one of the nine points
    e1, e2, e3, (s, 1, s), (s, 1, -s), (-s, 1, s), (-s, 1, -s), (0, 1, s), (0, 1, -s),  s^2 = -3.
The block certificates show that F(a x + b y, g x + d y, c z) = c^4 F(x, y, z) and c != 0 force
b = g = 0.  The script also checks the classical facts used to choose this route (F is smooth, the
nine homologies preserve F), which are not needed by the Lean proof.
"""
import itertools, os

# ----------------------------------------------------------------------------------------------
# bounded-degree ideal membership by linear algebra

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
    for e, c in f.dict().items():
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

def F(x, y, z): return x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4
def gF(x, y, z):
    return (4*x^3 - 42*x*y^2 + 14*x*z^2, -42*x^2*y + 36*y^3 + 6*y*z^2, 14*x^2*z + 6*y^2*z + 4*z^3)
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

Rx = PolynomialRing(QQ, 'x,y,z'); x, y, z = Rx.gens()
assert gF(x, y, z) == tuple(F(x, y, z).derivative(v) for v in (x, y, z))
assert Rx.ideal(list(gF(x, y, z))).dimension() == 0       # only the origin: F is smooth

# the nine homologies (classical check, over Q(s), s^2 = -3)
Ks = QuadraticField(-3, 's'); s = Ks.gen()
centres = [(1,0,0), (0,1,0), (0,0,1), (s,1,s), (s,1,-s), (-s,1,s), (-s,1,-s), (0,1,s), (0,1,-s)]
Rs = PolynomialRing(Ks, 'x,y,z'); X = vector(Rs, Rs.gens())
for Pc in centres:
    Pc = vector(Ks, Pc)
    g = vector(Ks, gF(*Pc))                       # the axis is the polar line grad F(P)
    assert g * Pc != 0
    hom = matrix.identity(Ks, 3) - 2 * Pc.column() * g.row() / (g * Pc)
    assert F(*(hom * X)) == F(*X)
print("smoothness and the nine homologies: ok")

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
# homology certificates

R = PolynomialRing(QQ, 'l0,l1,l2,p0,p1,p2', order='degrevlex'); l0, l1, l2, p0, p1, p2 = R.gens()
LP = ["l0", "l1", "l2", "p0", "p1", "p2"]
Pv = (p0, p1, p2)
def GI(e, l):
    g = gF(*cross(l, e)); return sum(Pv[i] * g[i] for i in range(3))
def eqII(l): return list(cross(gF(*Pv), l))
def bideg(f):
    ds = {(sum(e[:3]), sum(e[3:])) for e in f.exponents()}
    assert len(ds) == 1
    return ds.pop()
Rp = PolynomialRing(QQ, 'p0,p1,p2')
def bimons(a, b, lv):
    if a < 0 or b < 0: return []
    lm = [prod(v^k for v, k in zip(lv, e)) for e in IntegerVectors(a, len(lv))]
    return [R(m1) * R(m2) for m1 in lm for m2 in Rp.monomials_of_degree(b)]
def bicert(gens, target, lv):
    ta, tb = bideg(target)
    gd = [bideg(g) if g != 0 else None for g in gens]
    return find_cert(R, gens, target, lambda gi: bimons(ta - gd[gi][0], tb - gd[gi][1], lv))

PTS = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(1,1,1)]
HYP = [f"e{k}" for k in range(len(PTS))] + ["hII0", "hII1", "hII2"]

def chart(lvec, lv, targets):
    gens = [GI(e, lvec) for e in PTS] + eqII(lvec)
    out = []
    for T in targets:
        co = bicert(gens, T, lv)
        assert co is not None, T
        print("   target", T, "size", cert_size(co))
        out.append(co)
    return out

print("chart 1")
c1 = chart((l0, l1, l2), [l0, l1, l2],
           [l0^4 * p1 * (p2^2 - p0^2), l0^4 * p2 * (p2^2 - p0^2),
            l0^3 * (l0*p0 + l1*p1 + l2*p2) * (3*p1^2 + p2^2)])
print("chart 2")
c2 = chart((R(0), l1, l2), [l1, l2], [l1^3 * p0, l1^3 * p2 * (p2^2 + 3*p1^2)])
print("chart 3")
c3 = chart((R(0), R(0), l2), [l2], [l2^3 * p0, l2^3 * p1])

# ----------------------------------------------------------------------------------------------
# block certificates

S = PolynomialRing(QQ, 'a,b,g,d,c', order='degrevlex'); a, b, g, d, c = S.gens()
SN = ["a", "b", "g", "d", "c"]
BPTS = [(1,0,0),(0,1,0),(1,1,0),(1,-1,0),(2,1,0),(1,0,1),(0,1,1),(1,1,1)]
bgens = [F(a*u + b*v, g*u + d*v, c*w) - c^4 * F(u, v, w) for (u, v, w) in BPTS]
BH = [f"e{k}" for k in range(len(BPTS))]
def homcert(target):
    D = target.degree()
    return find_cert(S, bgens, target, lambda gi: list(S.monomials_of_degree(D - 4)))
print("block")
cb = []
for T in [c^6 * b, c^6 * g]:
    co = homcert(T)
    assert co is not None
    print("   target", T, "size", cert_size(co))
    cb.append(lincomb(co, BH, SN))

# ----------------------------------------------------------------------------------------------
# the Lean file

L = []
L.append("""import Mathlib

/-! Generated by certificates/opusbases/x45/quartic_certs.sage. The plane quartic
`F = x⁴ − 21x²y² + 9y⁴ + 7x²z² + 3y²z² + z⁴` of `X₀(45)`:

* `Fq_expand`: the fifteen coefficients `cf m A` of `F(A·(x, y, z))`;
* `chart1`, `chart2`, `chart3`: if `P · ∇F(ℓ × e) = 0` for all `e` and `∇F(P) × ℓ = 0`, then
  `P` satisfies the equations of the nine centres of homologies of `F` (up to powers of the
  leading coordinate of `ℓ`, and of `ℓ · P`);
* `block`: a block matrix `diag([[a, b], [g, d]], c)` preserving `F` has `c⁶b = c⁶g = 0`.

The cofactors were found by linear algebra in Sage; the kernel checks the polynomial identities. -/

namespace Paper60.OpusBases.X45

/-- The plane quartic of `X₀(45)`. -/
def Fq {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 4 - 21 * x ^ 2 * y ^ 2 + 9 * y ^ 4 + 7 * x ^ 2 * z ^ 2 + 3 * y ^ 2 * z ^ 2 + z ^ 4

/-- `∂F/∂x`. -/
def gF0 {R : Type*} [CommRing R] (x y z : R) : R := 4 * x ^ 3 - 42 * x * y ^ 2 + 14 * x * z ^ 2
/-- `∂F/∂y`. -/
def gF1 {R : Type*} [CommRing R] (x y z : R) : R :=
  -42 * x ^ 2 * y + 36 * y ^ 3 + 6 * y * z ^ 2
/-- `∂F/∂z`. -/
def gF2 {R : Type*} [CommRing R] (x y z : R) : R :=
  14 * x ^ 2 * z + 6 * y ^ 2 * z + 4 * z ^ 3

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

def chart_thm(name, extra, concl, cos, subst):
    used = [any(co[k] != 0 for co in cos) for k in range(len(HYP))]
    hn = [h if used[len(PTS) + k] else "_" for k, h in enumerate(["hII0", "hII1", "hII2"])]
    L.append("set_option maxHeartbeats 4000000 in")
    L.append(f"theorem {name} (l0 l1 l2 p0 p1 p2 : ℂ)" + extra)
    L.append("    (hI : ∀ e0 e1 e2 : ℂ, GI l0 l1 l2 p0 p1 p2 e0 e1 e2 = 0)")
    L.append(f"    ({hn[0]} : gF1 p0 p1 p2 * l2 - gF2 p0 p1 p2 * l1 = 0)")
    L.append(f"    ({hn[1]} : gF2 p0 p1 p2 * l0 - gF0 p0 p1 p2 * l2 = 0)")
    L.append(f"    ({hn[2]} : gF0 p0 p1 p2 * l1 - gF1 p0 p1 p2 * l0 = 0) :")
    L.append("    " + " ∧\n      ".join(concl) + " := by")
    for h in subst: L.append(f"  subst {h}")
    for k, e in enumerate(PTS):
        if used[k]: L.append(f"  have e{k} := hI ({e[0]}) ({e[1]}) ({e[2]})")
    L.append("  simp only [GI, gF0, gF1, gF2] at " + " ".join(h for k, h in enumerate(HYP) if used[k]))
    L.append("  refine ⟨" + ", ".join("?_" for _ in concl) + "⟩")
    for co in cos:
        L.append(wrap("  · " + lincomb(co, HYP, LP), indent="      "))
    L.append("")

chart_thm("chart1", "",
          ["l0 ^ 4 * (p1 * (p2 ^ 2 - p0 ^ 2)) = 0", "l0 ^ 4 * (p2 * (p2 ^ 2 - p0 ^ 2)) = 0",
           "l0 ^ 3 * ((l0 * p0 + l1 * p1 + l2 * p2) * (3 * p1 ^ 2 + p2 ^ 2)) = 0"], c1, [])
chart_thm("chart2", " (h0 : l0 = 0)",
          ["l1 ^ 3 * p0 = 0", "l1 ^ 3 * (p2 * (p2 ^ 2 + 3 * p1 ^ 2)) = 0"], c2, ["h0"])
chart_thm("chart3", " (h0 : l0 = 0) (h1 : l1 = 0)",
          ["l2 ^ 3 * p0 = 0", "l2 ^ 3 * p1 = 0"], c3, ["h0", "h1"])

L.append("set_option maxHeartbeats 4000000 in")
L.append("theorem block (a b g d c : ℂ)")
L.append("    (hP : ∀ x y z : ℂ, Fq (a * x + b * y) (g * x + d * y) (c * z) = c ^ 4 * Fq x y z) :")
L.append("    c ^ 6 * b = 0 ∧ c ^ 6 * g = 0 := by")
for k, e in enumerate(BPTS):
    L.append(f"  have e{k} := hP ({e[0]}) ({e[1]}) ({e[2]})")
L.append("  simp only [Fq] at " + " ".join(BH))
L.append("  refine ⟨?_, ?_⟩")
for p in cb:
    L.append(wrap("  · " + p, indent="      "))
L.append("")
L.append("end Paper60.OpusBases.X45")

out = "Paper60/OpusBases/X45/QuarticCert.lean"
if not os.path.isdir(os.path.dirname(out)):
    out = "QuarticCert.lean"
with open(out, "w") as fh:
    fh.write("\n".join(L) + "\n")
print("wrote", out)
