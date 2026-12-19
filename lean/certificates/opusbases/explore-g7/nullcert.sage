# Size estimate for the step-1 emptiness certificate: smallest m with x_i^m in (Q, g_D) for all i
# (N = 80, 98: the common zero set is {0}), or in the ideal of the exceptional points (N = 100).
# usage: sage nullcert.sage N
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']; T = load(os.path.join(here, 'dp6_%d.sobj' % N))
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)], order='degrevlex'); xs = R.gens()
Q = [R(q) for q in D['quads']]; nq = len(Q)
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
QS = T['QS'].row_space()
cC = next(e for e in identity_matrix(QQ, nq).rows() if e not in QS)
HC = sum(ci*h for ci, h in zip(cC, H))
I7 = identity_matrix(QQ, g); X = vector(R, xs)
gs = [(d.change_ring(R)*X) * HC.change_ring(R) * X for d in T['Ds'] if d not in matrix(QQ, [I7.list()]).row_space()]
I = R.ideal(Q + gs)
GB = I.groebner_basis()
print("N", N, ": Groebner basis of (Q, g_D): %d elements, max degree %d" % (len(GB), max(f.degree() for f in GB)))
if I.dimension() == 0:
    ms = [next(m for m in range(1, 40) if (x^m).reduce(GB) == 0) for x in xs]
    print("  exponents m_i with x_i^m_i in the ideal:", ms)
else:
    Irad = I.radical()
    print("  the ideal is radical:", Irad == I, " (exceptional points; certificate = ideal of the points)")
    J = I.saturation(Irad)[0]
