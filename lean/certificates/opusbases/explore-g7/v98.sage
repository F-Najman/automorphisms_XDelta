# Level 98: the special points and subspaces used in the README.
#  * v* = the unique point with >= 6 singular quadrics (Magma vertexloci.m K:=6 shows Sigma_6 = {v*}
#    over GF(97)); here: v* inside the (w2,w49) = (+,-) eigenplane over Q, and Q_{v*} ranks.
#  * the Lie algebra L of the stabilizer of Q_S, n = [L, L], the flag n^k V, H* = nV, and C cap H*:
#    four points over Q(sqrt5, sqrt-2), each with contact order 3.
#  * the eta-quotient gap: level-98 eta quotients miss exactly f49(tau) - 2 f49(2 tau).
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
D = load(os.path.join(here, 'data_98.sobj')); g = D['g']; T = load(os.path.join(here, 'dp6_98.sobj'))
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
AL = D['AL']
Vpm = (AL[2] - 1).right_kernel().intersection((AL[49] + 1).right_kernel())
S.<s0, s1, s2> = QQ[]
v = vector(S, list(vector(S, [s0, s1, s2]) * Vpm.basis_matrix().change_ring(S)))
MM = matrix(S, [h.change_ring(S) * v for h in H])
I6 = S.ideal(MM.minors(5))
print("points of the (+,-) plane with >= 6 singular quadrics:", [P.gens() for P in I6.radical().primary_decomposition()])
vs = vector(QQ, [5, -11, 4, 5, 2, 2, 1])
M = matrix(QQ, [h*vs for h in H])
Kv = M.left_kernel().basis_matrix()
print("v* =", vs, ": dim Q_v* =", Kv.nrows(), " ranks of an echelon basis of Q_v*:", [sum(c*h for c, h in zip(r, H)).rank() for r in Kv.rows()])
def br(a, b): return a*b - b*a
Ds = T['Ds']
n = [matrix(QQ, g, g, list(w)) for w in matrix(QQ, [br(a, b).list() for a in Ds for b in Ds]).row_space().basis()]
V = QQ^g
def img(ms, U): return sum([(U.basis_matrix()*m.transpose()).row_space() for m in ms], V.subspace([]))
flag = [V]
while flag[-1].dimension() > 0 and len(flag) < 8: flag.append(img(n, flag[-1]))
print("dim L =", len(Ds), " dim n =", len(n), " flag dims n^k V:", [U.dimension() for U in flag])
print("n^4 V = <v*>:", flag[4] == V.subspace([vs]))
eq = matrix(QQ, flag[1].basis()).right_kernel().basis()[0]
print("H* = nV has equation", eq)
J = R.ideal(Q + [sum(c*x for c, x in zip(eq, xs))])
print("C cap H*: degree of the scheme (affine Hilbert poly):", J.hilbert_polynomial(), " reduced:", J.radical().hilbert_polynomial())
J1 = R.ideal(Q + [sum(c*x for c, x in zip(eq, xs)), xs[6] - 1]).radical()
f = J1.elimination_ideal([xs[i] for i in range(g) if i != 5]).gens()[0].univariate_polynomial()
K = NumberField(f.factor()[0][0], 'a')
print("field of the 4 points: quadratic subfields", [L[0].defining_polynomial().discriminant().squarefree_part() for L in K.subfields(2)])
