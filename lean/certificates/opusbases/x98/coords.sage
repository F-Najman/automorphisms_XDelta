# X₀(98): derivation of the canonical coordinates used in forms.py (YC, YF).
#
# Run from lean/ with `sage certificates/opusbases/x98/coords.sage`. Reads the canonical model of the
# explorer (certificates/opusbases/explore-g7/data_98.sobj: Sage's integral echelon basis of
# S₂(Γ₀(98)) to precision 86 and the ten quadrics in it) and recomputes, step by step:
#   1. the nine quadrics Q_S of the singular sextic del Pezzo surface (contractions of the 16 linear
#      syzygies), its Lie algebra L and the nilradical n = [L, L];
#   2. a unimodular basis adapted to ker n ⊂ ker n² ⊂ ker n³ ⊂ (left ker n)^⊥;
#   3. the eigenbasis of the torus element T ∈ L with weights (0, 1, 1, 2, 2, 3, 4);
#   4. a shift and scalings that turn Q_S into the nine binomial quadrics of QData.lean, and the
#      torus rescaling x_i ↦ s tʷ x_i (s = 560000, t = 1/70) that makes the forms integral;
#   5. the coordinate forms y = Bf⁻¹ (echelon basis) in terms of the six eta quotients and f = 49a.
# It asserts that the result is the table (YC | YF) hard-coded in forms.py. Nothing here is read by
# Lean; the Lean proof only uses the hard-coded coordinates, whose properties it checks itself.
import sys
from pathlib import Path
from sage.matrix.matrix_integer_dense_saturation import saturation
from sage.modular.etaproducts import qexp_eta

root = Path.cwd()
E = root / "certificates/opusbases/explore-g7"
D = load(str(E / "data_98.sobj"))
g = D['g']
assert g == 7
R0 = PolynomialRing(QQ, ['x%d' % i for i in range(g)])
xs = R0.gens()
Q = [R0(q) for q in D['quads']]
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]


def symvec(Mx):
    return vector(QQ, [Mx[i, j] for i in range(g) for j in range(i, g)])


def lie_algebra(HS):
    Span = matrix(QQ, [symvec(h) for h in HS]).row_space()
    compl = Span.basis_matrix().right_kernel_matrix()
    Eb = [matrix(QQ, g, g, {(i, j): 1}) for i in range(g) for j in range(g)]
    cols = [sum([list(compl * symvec(e.transpose() * h + h * e)) for h in HS], []) for e in Eb]
    Lk = matrix(QQ, cols).left_kernel()
    return [matrix(QQ, g, g, list(r)) for r in Lk.basis_matrix().echelon_form().rows()]


def br(a, b):
    return a * b - b * a


# 1. Q_S from the linear syzygies, the Lie algebra and its nilradical (echelon coordinates)
mons3 = sorted(set(m for x in xs for q in Q for m in (x * q).monomials()))
Msyz = matrix(QQ, [[(xs[i] * Q[k]).monomial_coefficient(m) for m in mons3]
                   for k in range(10) for i in range(g)])
Sy = Msyz.left_kernel().basis_matrix()
assert Sy.nrows() == 16
QS = matrix(QQ, [[s[k * g + v] for k in range(10)] for s in Sy.rows() for v in range(g)]).row_space()
assert QS.dimension() == 9
HS = [sum(c * h for c, h in zip(r, H)) for r in QS.basis()]
Ds = lie_algebra(HS)
assert len(Ds) == 5
n = [matrix(QQ, g, g, list(v)) for v in
     matrix(QQ, [br(a, b).list() for a in Ds for b in Ds]).row_space().basis()]
assert len(n) == 3


def kerof(ms):
    return matrix(QQ, sum([m.rows() for m in ms], [])).right_kernel()


# 2. unimodular basis adapted to the flag
n2 = [a * b for a in n for b in n]
n3 = [a * b * c for a in n for b in n for c in n]
lk = matrix(QQ, sum([m.columns() for m in n], [])).right_kernel().basis()[0]
chain = [kerof(n), kerof(n2), kerof(n3), matrix(QQ, [lk]).right_kernel(), QQ ** g]
assert [U.dimension() for U in chain] == [1, 3, 5, 6, 7]
basis = matrix(ZZ, 0, g)
for U in chain:
    Mx = U.basis_matrix()
    Mx = (Mx * Mx.denominator()).change_ring(ZZ)
    Sat = saturation(Mx).LLL()
    if basis.nrows() == 0:
        basis = Sat
        continue
    C = Sat.change_ring(QQ).solve_left(basis.change_ring(QQ)).change_ring(ZZ)
    Dm, Pm, Qs = C.smith_form()
    assert all(Dm[i, i] == 1 for i in range(C.nrows()))
    comp = Qs.inverse()[C.nrows():] * Sat
    basis = basis.stack(comp.LLL())
B0 = basis.transpose()
assert abs(B0.det()) == 1

# 3. the torus element and its eigenbasis (in B0 coordinates)
X = vector(R0, xs)
Bx = B0.change_ring(R0) * X
Qn = [q(*Bx) for q in Q]
mons = sorted(set(m for q in Qn for m in q.monomials()), reverse=True)
Qe = [sum(c * m for c, m in zip(r, mons)) for r in
      matrix(QQ, [[q.monomial_coefficient(m) for m in mons] for q in Qn]).echelon_form().rows()]
He = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Qe]
Sy2 = matrix(QQ, [[(xs[i] * Qe[k]).monomial_coefficient(m) for m in
                   sorted(set(mm for x in xs for q in Qe for mm in (x * q).monomials()))]
                  for k in range(10) for i in range(g)]).left_kernel().basis_matrix()
QS2 = matrix(QQ, [[s[k * g + v] for k in range(10)] for s in Sy2.rows() for v in range(g)]).row_space()
Ds2 = lie_algebra([sum(c * h for c, h in zip(r, He)) for r in QS2.basis()])
n2b = [matrix(QQ, g, g, list(v)) for v in
       matrix(QQ, [br(a, b).list() for a in Ds2 for b in Ds2]).row_space().basis_matrix()
       .echelon_form().rows()]
T = Ds2[1] * (-793 / 3150)
assert T.diagonal() == [0, 1, 1, 2, 2, 3, 4]
for N, pos in zip(n2b, [(0, 1), (0, 2), (0, 3)]):
    T = T - T[pos] * N / N[pos]
cols = []
for w in [0, 1, 2, 3, 4]:
    for v in (T - w).right_kernel().basis():
        v = v * v.denominator()
        cols.append(v / gcd(v.list()))
Pe = matrix(QQ, cols).transpose()

# 4. shift, scalings, torus rescaling
a, b, c, d = 1 / 7840, -1 / 140, 1 / 39200, 1 / 43904000
Msc = diagonal_matrix(QQ, [1, 1, 1, a, b, c, d])
Msc[4, 3] = -560 * a
w8 = [0, 1, 1, 2, 2, 3, 4]
mu = [560000 * (1 / 70) ** wi for wi in w8]
Bf = B0 * Pe * Msc * diagonal_matrix(QQ, [1 / m for m in mu])
x0, x1, x2, x3, x4, x5, x6 = xs
QSbin = [x1 ** 2 - 5 * x1 * x2 + 5 * x2 ** 2 - x0 * x3, x1 * x3 - x2 * x4,
         5 * x2 * x3 + x1 * x4 - 5 * x2 * x4 + x0 * x5, x3 ** 2 + x2 * x5, x3 * x4 + x1 * x5,
         x4 ** 2 + 5 * x1 * x5 - 5 * x2 * x5 - x0 * x6, x3 * x5 + x2 * x6, x4 * x5 + x1 * x6,
         x5 ** 2 - x3 * x6]
Bfx = Bf.change_ring(R0) * X
Qf = [q(*Bfx) for q in Q]
mons2 = [xs[i] * xs[j] for i in range(g) for j in range(i, g)]
span_f = matrix(QQ, [[q.monomial_coefficient(m) for m in mons2] for q in Qf]).row_space()
for q in QSbin:
    assert vector(QQ, [q.monomial_coefficient(m) for m in mons2]) in span_f

# 5. the forms in terms of the eta quotients and f = 49a
P = 90
Rq = PowerSeriesRing(QQ, 'q', default_prec=P)
qq = Rq.gen()
ETA = [{7: 1, 14: 1, 49: 1, 98: 1}, {2: 1, 7: 1, 14: 1, 49: 1}, {1: 1, 7: 1, 14: 1, 98: 1},
       {1: 1, 2: 1, 7: 1, 14: 1}, {1: -1, 2: 2, 7: 1, 14: 1, 49: 2, 98: -1},
       {1: 2, 2: -1, 7: 1, 14: 1, 49: -1, 98: 2}]


def etaq(r):
    f = Rq(1)
    for de, rr in r.items():
        f = f * Rq(qexp_eta(ZZ[['q']], P // de + 2)(qq ** de).add_bigoh(P)) ** rr
    return (f * qq ** (sum(de * rr for de, rr in r.items()) // 24)).add_bigoh(P)


f49 = CuspForms(Gamma0(49), 2).newforms('a')[0]
gens = [etaq(r) for r in ETA] + [Rq([f49[i] for i in range(P)]).add_bigoh(P)]
Gm = matrix(QQ, [h.padded_list(P) for h in gens])
basis98 = D['basis']
U = Gm[:, :basis98.ncols()].solve_left(basis98.change_ring(QQ))
assert U * Gm[:, :basis98.ncols()] == basis98
W = Bf.inverse() * U
YC = [[280000, -204215, -543015, 0, -32805, -651605],
      [-53200, 88740, 180140, -3600, 29380, 140780],
      [0, 36936, 77976, 0, 5832, 54872],
      [0, 6768, 11248, 0, 1296, 5776],
      [-5600, 16120, 25720, -800, 5640, 15240],
      [0, -1184, -1504, 0, -288, -608],
      [0, 192, 192, 0, 64, 64]]
YF = [0, -11200, 0, 0, -1600, 0, 0]
assert W == matrix(QQ, [row + [yf] for row, yf in zip(YC, YF)]), W
print("coordinates reproduced: YC, YF of forms.py")
