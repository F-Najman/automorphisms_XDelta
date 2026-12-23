"""X_0(34): algebra certificates for the automorphisms of the plane quartic

    F = -x^4 - 6 x^2 y^2 + 8 y^4 - 8 x^2 z^2 + 6 y^2 z^2 + z^4

(the model F34 of explore-shift8/planequartics with (x0, x1, x2) = (x, y, z)).

Run from the Lean project root:

    sage certificates/opusbases/x34/quartic_certs.sage

It writes Paper60/OpusBases/X34/QuarticCert.lean.  Everything in that file is checked by the Lean
kernel (`ring`, `linear_combination`); this script only searches for the cofactors.

Mathematics.  Let A in GL_3(C) with F(A x) = lam F(x), with columns c0, c1, c2.  F is even in
each variable, so for each column P = c_j, with U, V the two other columns in cyclic order,
F(xU + yV + zP) = F(xU + yV - zP).  As for X_0(43), comparing the coefficients of z and z^3 gives,
with l = U x V (so l.P = det A != 0),

    (I)   P . grad F(l x e) = 0   for all e,
    (II)  grad F(P) x l = 0,

and then the polar cubic of P contains the polar line of P:  P . grad F(grad F(P) x e) = 0 for
all e.  These ten forms of degree 10 in P generate an ideal whose components are (p1, p2),
(p0, p2), (p0, p1) and the irrelevant ideal; the certificates `centre_cert` show

    (p0 p1)^7 = (p0 p2)^7 = (p1 p2)^7 = 0,

so every column of A has a single nonzero entry: A is a permutation matrix times a diagonal
matrix.  `monomial_cert` runs through the 27 patterns: if two columns share their row, det A = 0;
for the five non-identity permutations the certificates give d^8 = 0 for the entry d of the first
column (the invariants m_ij^2 / (a_i a_j) of F, -9/2, -64, 9/2 for the pairs 01, 02, 12, are
distinct); only the diagonal pattern remains.  The script also checks the classical facts behind
this route (F is smooth; the three sign changes preserve F; the ideal has no other component),
which are not needed by the Lean proof.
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

def F(x, y, z): return -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4
def gF(x, y, z):
    return (-4*x^3 - 12*x*y^2 - 16*x*z^2,
            -12*x^2*y + 32*y^3 + 12*y*z^2,
            -16*x^2*z + 12*y^2*z + 4*z^3)
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

Rx = PolynomialRing(QQ, 'x,y,z'); x, y, z = Rx.gens()
assert gF(x, y, z) == tuple(F(x, y, z).derivative(v) for v in (x, y, z))
assert Rx.ideal(list(gF(x, y, z))).dimension() == 0       # only the origin: F is smooth
assert F(-x, y, z) == F(x, y, z) and F(x, -y, z) == F(x, y, z) and F(x, y, -z) == F(x, y, z)
print("smoothness and the three homologies diag(-1, 1, 1), diag(1, -1, 1), diag(1, 1, -1): ok")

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
primes = [Pp for Q, Pp in I.complete_primary_decomposition()]
assert set(primes) == {R.ideal([p1, p2]), R.ideal([p0, p2]), R.ideal([p0, p1]),
                       R.ideal([p0, p1, p2])}
print("centre ideal: components e0, e1, e2 and the irrelevant ideal: ok")
KC = 7
ccos = []
CT = [(p0 * p1)^KC, (p0 * p2)^KC, (p1 * p2)^KC]
for T in CT:
    co = find_cert(R, cgens, T, lambda gi: list(R.monomials_of_degree(2 * KC - 10)))
    assert co is not None, T
    print("   centre target", T, "size", cert_size(co))
    ccos.append(lincomb(co, HYP, PN))

# ----------------------------------------------------------------------------------------------
# the monomial certificates

MN = [f"a{i}{j}" for i in range(3) for j in range(3)] + ["lam"]
RM = PolynomialRing(QQ, MN); MV = RM.gens(); lam = MV[9]
AM = matrix(RM, 3, 3, MV[:9])
EPTS = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]
EH = [f"e{k + 1}" for k in range(len(EPTS))]
# m_ij^2 / (a_i a_j) for the pairs 01, 02, 12
assert [36 / (-1 * 8), 64 / (-1 * 1), 36 / (8 * 1)] == [QQ(-9/2), -64, QQ(9/2)]
mcos = []
for s in itertools.permutations(range(3)):
    if s == (0, 1, 2): continue
    A = AM.subs({AM[i, j]: 0 for i in range(3) for j in range(3) if s[j] != i})
    hyps = [F(*(A * vector(RM, pt))) - lam * F(*pt) for pt in EPTS]
    d0 = A[s[0], 0]
    co = (d0^8).lift(RM.ideal(hyps))
    assert sum(c * h for c, h in zip(co, hyps)) == d0^8
    print("   permutation", s, "target", d0^8, "size", cert_size(co))
    mcos.append((s, str(d0), lincomb(co, EH, MN)))
# the diagonal pattern: d_i^4 = lam = d_i^2 d_j^2
A = diagonal_matrix(RM, [MV[0], MV[4], MV[8]])
assert [F(*(A * vector(RM, pt))) - lam * F(*pt) for pt in EPTS[:3]] == \
    [-(MV[0]^4 - lam), 8 * (MV[4]^4 - lam), MV[8]^4 - lam]

# ----------------------------------------------------------------------------------------------
# the Lean file

L = []
L.append("""import Mathlib

/-! Generated by certificates/opusbases/x34/quartic_certs.sage. The plane quartic
`F = −x⁴ − 6x²y² + 8y⁴ − 8x²z² + 6y²z² + z⁴` of `X₀(34)`:

* `Fq_expand`: the fifteen coefficients `cf m A` of `F(A·(x, y, z))`;
* `centre_cert`: if the polar cubic `P · ∇F(w)` of `P` vanishes on the polar line
  `∇F(P) · w = 0` of `P`, then `(p₀p₁)⁷ = (p₀p₂)⁷ = (p₁p₂)⁷ = 0`, i.e. `P` is a multiple of a
  coordinate vector;
* `monomial_cert`: if every column of `A` has at most one nonzero entry, `det A ≠ 0` and
  `F ∘ A = λF`, then `A` is diagonal.

The cofactors were found by linear algebra in Sage; the kernel checks the polynomial identities. -/

namespace Paper60.OpusBases.X34

/-- The plane quartic of `X₀(34)`. -/
def Fq {R : Type*} [CommRing R] (x y z : R) : R :=
  -x ^ 4 - 6 * x ^ 2 * y ^ 2 + 8 * y ^ 4 - 8 * x ^ 2 * z ^ 2 + 6 * y ^ 2 * z ^ 2 + z ^ 4

/-- `∂F/∂x`. -/
def gF0 {R : Type*} [CommRing R] (x y z : R) : R :=
  -4 * x ^ 3 - 12 * x * y ^ 2 - 16 * x * z ^ 2
/-- `∂F/∂y`. -/
def gF1 {R : Type*} [CommRing R] (x y z : R) : R :=
  -12 * x ^ 2 * y + 32 * y ^ 3 + 12 * y * z ^ 2
/-- `∂F/∂z`. -/
def gF2 {R : Type*} [CommRing R] (x y z : R) : R :=
  -16 * x ^ 2 * z + 12 * y ^ 2 * z + 4 * z ^ 3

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
L.append(f"then `(p₀p₁)⁷ = (p₀p₂)⁷ = (p₁p₂)⁷ = 0`. -/")
L.append("theorem centre_cert (p0 p1 p2 : ℂ)")
L.append("    (h : ∀ e0 e1 e2 : ℂ,")
L.append("      GI (gF0 p0 p1 p2) (gF1 p0 p1 p2) (gF2 p0 p1 p2) p0 p1 p2 e0 e1 e2 = 0) :")
L.append(f"    (p0 * p1) ^ {KC} = 0 ∧ (p0 * p2) ^ {KC} = 0 ∧ (p1 * p2) ^ {KC} = 0 := by")
for k, e in enumerate(PTS):
    L.append(f"  have e{k} := h ({e[0]}) ({e[1]}) ({e[2]})")
L.append("  simp only [GI, gF0, gF1, gF2] at " + " ".join(HYP))
L.append("  refine ⟨?_, ?_, ?_⟩")
for pc in ccos:
    L.append(wrap("  · " + pc, indent="      "))
L.append("")

L.append("set_option maxHeartbeats 4000000 in")
L.append("/-- **The monomial certificate.** A matrix with at most one nonzero entry in each column,")
L.append("nonzero determinant and `F ∘ A = λF` is diagonal. -/")
L.append("theorem monomial_cert (a00 a01 a02 a10 a11 a12 a20 a21 a22 lam : ℂ)")
L.append("    (c0 : a00 * a10 = 0 ∧ a00 * a20 = 0 ∧ a10 * a20 = 0)")
L.append("    (c1 : a01 * a11 = 0 ∧ a01 * a21 = 0 ∧ a11 * a21 = 0)")
L.append("    (c2 : a02 * a12 = 0 ∧ a02 * a22 = 0 ∧ a12 * a22 = 0)")
L.append("    (hd : a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +")
L.append("      a02 * a10 * a21 - a02 * a11 * a20 ≠ 0)")
L.append("    (hP : ∀ x y z : ℂ, Fq (a00 * x + a01 * y + a02 * z) (a10 * x + a11 * y + a12 * z)")
L.append("      (a20 * x + a21 * y + a22 * z) = lam * Fq x y z) :")
L.append("    a01 = 0 ∧ a02 = 0 ∧ a10 = 0 ∧ a12 = 0 ∧ a20 = 0 ∧ a21 = 0 := by")
L.append("  have col : ∀ p q r : ℂ, p * q = 0 ∧ p * r = 0 ∧ q * r = 0 →")
L.append("      (q = 0 ∧ r = 0) ∨ (p = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 0) := by")
L.append("    rintro p q r ⟨h1, h2, h3⟩")
L.append("    by_cases hp : p = 0")
L.append("    · by_cases hq : q = 0")
L.append("      · exact Or.inr (Or.inr ⟨hp, hq⟩)")
L.append("      · exact Or.inr (Or.inl ⟨hp, (mul_eq_zero.mp h3).resolve_left hq⟩)")
L.append("    · exact Or.inl ⟨(mul_eq_zero.mp h1).resolve_left hp, (mul_eq_zero.mp h2).resolve_left hp⟩")
for k, e in enumerate(EPTS):
    L.append(f"  have e{k + 1} := hP {e[0]} {e[1]} {e[2]}")
L.append("  simp only [Fq] at " + " ".join(EH))
L.append("  -- the column of the nonzero entry: first, second or third row")
L.append("  rcases col _ _ _ c0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>")
L.append("  rcases col _ _ _ c1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>")
L.append("  rcases col _ _ _ c2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>")
L.append("  subst h1 h2 h3 h4 h5 h6 <;>")
L.append("  try first")
L.append("    | exact (hd (by ring1)).elim")
L.append("    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩")
for s, d0, lc in mcos:
    L.append(f"  · -- the permutation {s}")
    L.append(f"    have hz : {d0} ^ 8 = 0 := by")
    L.append(wrap("      " + lc, indent="        "))
    L.append(f"    have h0 : {d0} = 0 := pow_eq_zero_iff (by norm_num) |>.mp hz")
    L.append("    subst h0")
    L.append("    exact (hd (by ring)).elim")
L.append("")
L.append("end Paper60.OpusBases.X34")

out = "Paper60/OpusBases/X34/QuarticCert.lean"
if not os.path.isdir(os.path.dirname(out)):
    out = "QuarticCert.lean"
with open(out, "w") as fh:
    fh.write("\n".join(L) + "\n")
print("wrote", out)
