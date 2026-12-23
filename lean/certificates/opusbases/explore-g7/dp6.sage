# The sextic del Pezzo surface through the canonical curve: Q_S = sum of Q_P over rational points P of
# the curve (images of the cusp at infinity under the Atkin-Lehner group), its Lie algebra of
# infinitesimal automorphisms, toric coordinates.  usage: sage dp6.sage N
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]
nq = len(Q)
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
AL = D['AL']
# rational points: orbit of the cusp at infinity
pts = [vector(QQ, [1] + [0]*(g-1))]
for W in AL.values():
    pts = pts + [W * P for P in pts]
pts = [P for P in pts]
uniq = []
for P in pts:
    if all(matrix([P, P2]).rank() == 2 for P2 in uniq): uniq.append(P)
print("rational cusp images:", len(uniq), " on C:", all(q(*P) == 0 for q in Q for P in uniq))
def Qsing(P):
    M = matrix(QQ, [h*P for h in H])
    return M.left_kernel()
QS = sum([Qsing(P) for P in uniq], (QQ^nq).subspace([]))
print("dims of Q_P:", [Qsing(P).dimension() for P in uniq], " dim of their sum:", QS.dimension())
HS = [sum(c*h for c, h in zip(row, H)) for row in QS.basis()]
# Lie algebra: D with D^T H + H D in span(HS) for all H in HS
def symvec(M): return vector(QQ, [M[i, j] for i in range(g) for j in range(i, g)])
SpanS = matrix(QQ, [symvec(h) for h in HS]).row_space()
Pr = SpanS.basis_matrix().right_kernel_matrix()  # vectors orthogonal... use complement test via rank
unk = []
E = [matrix(QQ, g, g, {(i, j): 1}) for i in range(g) for j in range(g)]
rows = []
# condition: symvec(E^T h + h E) projected to quotient by SpanS vanishes. Build linear map D -> (quotients)
Qmat = SpanS.basis_matrix()
compl = Qmat.right_kernel_matrix()       # rows c with c . v = 0 for v in SpanS? (orthogonal complement)
cols = []
for e in E:
    col = []
    for h in HS:
        col += list(compl * symvec(e.transpose()*h + h*e))
    cols.append(col)
L = matrix(QQ, cols).left_kernel()       # combinations of E giving zero
print("Lie algebra of the stabilizer of Q_S: dimension", L.dimension(), "(scalars included)")
Ds = [sum(c*e for c, e in zip(v, E)) for v in L.basis()]
print("commutative:", all(A*B == B*A for A in Ds for B in Ds))
# simultaneous eigenvectors
Dgen = sum(ZZ.random_element(1, 50)*d for d in Ds)
print("char poly of a generic element factors:", Dgen.charpoly().factor())
save({'QS': QS.basis_matrix(), 'Ds': Ds, 'pts': uniq}, os.path.join(here, 'dp6_%d.sobj' % N))
