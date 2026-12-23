# Toric coordinates of the sextic del Pezzo S (levels 80, 100): weights, binomial quadrics, the
# equation of the curve on S, and the group of monomial automorphisms of S preserving the curve.
# usage: sage toric.sage N
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
T = load(os.path.join(here, 'dp6_%d.sobj' % N))
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]; nq = len(Q)
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
Ds = T['Ds']
# remove scalars: pick two independent traceless elements
I7 = identity_matrix(QQ, g)
tl = [d - d.trace()/g * I7 for d in Ds]
M = matrix(QQ, [d.list() for d in tl]); basis = M.row_space().basis()
D1, D2 = [matrix(QQ, g, g, list(b)) for b in basis[:2]]
Dg = D1 + 17*D2
ev = Dg.eigenvectors_right()
P = matrix(QQ, [v[1][0] for v in ev]).transpose()        # columns: eigenvectors = toric coordinate points
w1 = [ (P.inverse()*D1*P)[i, i] for i in range(g)]; w2 = [(P.inverse()*D2*P)[i, i] for i in range(g)]
print("weights (D1, D2) of the 7 eigen-directions:", list(zip(w1, w2)))
# integral lattice: find affine change making weights the hexagon lattice points
cen = (sum(w1)/g, sum(w2)/g)
pts = [vector(QQ, [a - cen[0], b - cen[1]]) for a, b in zip(w1, w2)]
print("centred weights:", pts)
# new coordinates y = P^{-1} x ; substitute x = P y into the quadrics
Ry = PolynomialRing(QQ, ['y%d' % i for i in range(g)]); ys = Ry.gens()
sub = list(P.change_ring(Ry) * vector(Ry, ys))
Qy = [Ry(q(*sub)) for q in Q]
QSb = T['QS']
QSy = [sum(c*q for c, q in zip(row, Qy)) for row in QSb.rows()]
# binomial basis of Q_S in y-coordinates: echelonize
mons = sorted(set(m for q in Qy for m in q.monomials()), reverse=True)
Mat = matrix(QQ, [[q.monomial_coefficient(m) for m in mons] for q in QSy]).echelon_form()
QSy = [sum(c*m for c, m in zip(r, mons)) for r in Mat.rows()]
print("Q_S in toric coordinates (echelon):")
for q in QSy: print("   ", q)
# the extra quadric: complement of Q_S in Q
full = matrix(QQ, [[q.monomial_coefficient(m) for m in mons] for q in Qy])
extra = [r for r in full.rows() if r not in Mat.row_space()][0]
qC = sum(c*m for c, m in zip(extra, mons))
# reduce qC modulo Q_S (normal form w.r.t. echelon pivots)
piv = Mat.pivots()
v = vector(QQ, [qC.monomial_coefficient(m) for m in mons])
for r, pcol in zip(Mat.rows(), piv): v = v - v[pcol]*r
qC = sum(c*m for c, m in zip(v, mons))
print("extra quadric (reduced mod Q_S):", qC, "  #terms", len(qC.monomials()))
save({'P': P, 'w': list(zip(w1, w2)), 'QSy': [str(q) for q in QSy], 'qC': str(qC)}, os.path.join(here, 'toric_%d.sobj' % N))
