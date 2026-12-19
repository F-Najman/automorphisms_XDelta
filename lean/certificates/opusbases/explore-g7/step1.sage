# Step 1 data: the vector fields D (non-scalar part of the Lie algebra of Q_S) satisfy
#   D^T H + H D in span(Q_S) for H in Q_S              (linear identities)
# and the common zeros of Q and g_D(P) = P^T D^T H_C P (D in the Lie algebra) are listed; at each such
# point P we check Q_P is inside Q_S.  Also: which pairs of rational cusp images already span Q_S.
# usage: sage step1.sage N
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']; T = load(os.path.join(here, 'dp6_%d.sobj' % N))
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]; nq = len(Q)
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
QS = T['QS'].row_space()
HS = [sum(c*h for c, h in zip(r, H)) for r in QS.basis()]
cC = next(e for e in identity_matrix(QQ, nq).rows() if e not in QS)
HC = sum(ci*h for ci, h in zip(cC, H))
I7 = identity_matrix(QQ, g)
Ds = [d for d in T['Ds'] if d not in matrix(QQ, [I7.list()]).row_space() or True]
def symvec(M): return vector(QQ, [M[i, j] for i in range(g) for j in range(i, g)])
SpanS = matrix(QQ, [symvec(h) for h in HS]).row_space()
ok = all(symvec(d.transpose()*h + h*d) in SpanS for d in Ds for h in HS)
print("N", N, ": Lie algebra dim", len(Ds), " identities D^T H + H D in span(Q_S):", ok)
X = vector(R, xs)
gs = [(d.change_ring(R)*X) * HC.change_ring(R) * X for d in Ds]
J = R.ideal(Q + gs)
print("  common zeros of Q and the g_D: affine dim", J.dimension())
bad = []
if J.dimension() > 0:
    for Pr in J.radical().primary_decomposition():
        if Pr.dimension() != 1: print("   non-point component!", Pr); continue
        V = Pr.variety(QQbar) if False else None
        # rational point: solve linear equations
        lin = [f for f in Pr.gens() if f.degree() == 1]
        if len(lin) == g - 1:
            M = matrix(QQ, [[f.monomial_coefficient(x) for x in xs] for f in lin])
            P = M.right_kernel().basis()[0]
            QP = matrix(QQ, [h*P for h in H]).left_kernel()
            print("   point", P, " dim Q_P", QP.dimension(), " Q_P inside Q_S:", QP.is_subspace(QS))
            bad.append(P)
        else:
            print("   non-rational point component:", Pr.gens())
pts = T['pts']
def QPs(P): return matrix(QQ, [h*P for h in H]).left_kernel()
for a, b in itertools.combinations(range(len(pts)), 2):
    print("  cusps", a, b, ": dim(Q_Pa + Q_Pb) =", (QPs(pts[a]) + QPs(pts[b])).dimension())
for tri in itertools.combinations(range(len(pts)), 3):
    print("  cusps", tri, ": dim of the sum of Q_P =", sum([QPs(pts[a]) for a in tri], (QQ^nq).subspace([])).dimension())
print("  rational cusp images used:", [list(P) for P in pts])
