# Is there a proper subspace Q_S of the quadrics spanned by the Q_P (quadrics singular at P), P on C?
# Points: rational cusp images and F_p-points.   usage: sage span84.sage N [p]
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1]); p = ZZ(sys.argv[2]) if len(sys.argv) > 2 else 1009
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
F = GF(p)
R = PolynomialRing(F, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]; nq = len(Q)
H = [matrix(F, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
def QP(P): return matrix(F, [h*P for h in H]).left_kernel()
# F_p points of C: intersect with random linear spaces of codim g-2 (affine chart)
pts = []
import random
tries = 0
while len(pts) < 12 and tries < 400:
    tries += 1
    L = [sum(F.random_element()*x for x in xs)]
    J = R.ideal(Q + L + [xs[0] - 1])
    try:
        V = J.variety()
    except Exception:
        continue
    for s in V:
        P = vector(F, [s[x] for x in xs]); pts.append(P)
print("N", N, "p", p, ": found", len(pts), "points; dims of Q_P:", sorted(set(QP(P).dimension() for P in pts)))
S = sum([QP(P) for P in pts], (F^nq).subspace([]))
print("  dim of span of Q_P:", S.dimension(), " (all quadrics:", nq, ")")
# Lie algebra of the stabilizer of S
HS = [sum(c*h for c, h in zip(r, H)) for r in S.basis()]
def symvec(M): return vector(F, [M[i, j] for i in range(g) for j in range(i, g)])
Sp = matrix(F, [symvec(h) for h in HS]).row_space()
Cp = Sp.basis_matrix().right_kernel_matrix()
E = [matrix(F, g, g, {(i, j): 1}) for i in range(g) for j in range(g)]
cols = [sum([list(Cp * symvec(e.transpose()*h + h*e)) for h in HS], []) for e in E]
Lk = matrix(F, cols).left_kernel()
print("  Lie algebra of the stabilizer of span(Q_P): dim", Lk.dimension())
