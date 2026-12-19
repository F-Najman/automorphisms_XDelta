# For each involution of the modular group (over F_p): the decomposition of the quadric space,
# pure-x / pure-y quadrics and their ranks, and dim Q_v at the points of the fixed loci.
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1]); p = ZZ(sys.argv[2]) if len(sys.argv) > 2 else 97
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
Fp = GF(p)
R = PolynomialRing(Fp, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]
def hess(q): return matrix(Fp, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j]))
H = [hess(q) for q in Q]
G = load(os.path.join(here, 'G_%d_%d.sobj' % (N, p)))
# the action on quadrics: q -> q(Ax); matrix B with q_k(Ax) = sum B_kl q_l
mons = [xs[i]*xs[j] for i in range(g) for j in range(i, g)]
def coeffs(q): return vector(Fp, [q.monomial_coefficient(m) for m in mons])
QM = matrix(Fp, [coeffs(q) for q in Q])
def qact(A):
    ys = A.change_ring(R) * vector(R, xs)
    return QM.solve_left(matrix(Fp, [coeffs(q(*ys)) for q in Q]))
def dimQv(v):
    M = matrix(Fp, [Hk * v for Hk in H])
    return len(Q) - M.rank()
center = [A for A in G if all(A*B == B*A for B in G)]
print("N", N, "|G|", len(G), "|Z(G)|", len(center))
for A in G:
    if A == 1 or A*A != 1: continue
    a = (A - 1).right_kernel().dimension()
    Vp = (A - 1).right_kernel().basis_matrix(); Vm = (A + 1).right_kernel().basis_matrix()
    # change of coordinates: x = Vp^T u + Vm^T w  (u: invariant coords, w: anti-invariant coords)
    C = block_matrix([[Vp], [Vm]]).transpose()      # columns: eigenvectors
    Qn = [q(*(C.change_ring(R) * vector(R, xs))) for q in Q]
    Bq = qact(A)
    plus = (Bq - 1).left_kernel().dimension()
    # pure parts in the new coordinates: first a coordinates invariant
    xp = xs[:a]; ym = xs[a:]
    span = matrix(Fp, [vector(Fp, [qq.monomial_coefficient(m) for m in mons]) for qq in Qn])
    def sub_dim(monset):
        idx = [i for i, m in enumerate(mons) if m in monset]
        other = [i for i in range(len(mons)) if i not in idx]
        K = span.matrix_from_columns(other).left_kernel()
        return K.dimension(), [ (K.basis_matrix() * span).rows() ]
    px = set(xs[i]*xs[j] for i in range(a) for j in range(i, a))
    py = set(xs[i]*xs[j] for i in range(a, g) for j in range(i, g))
    dx, Kx = sub_dim(px); dy, Ky = sub_dim(py)
    def rk(v): return hess(sum(c*m for c, m in zip(v, mons))).rank()
    rx = [rk(v) for v in Kx[0]]; ry = [rk(v) for v in Ky[0]]
    central = A in center
    # dim Q_v at random points of the two fixed linear spaces
    dv1 = sorted(set(dimQv(Vp.transpose() * random_vector(Fp, a)) for _ in range(5)))
    dv2 = sorted(set(dimQv(Vm.transpose() * random_vector(Fp, g - a)) for _ in range(5)))
    print("  involution: quotient genus %d, central %s, dim Q+ %d, Q- %d, pure-x %d (ranks %s), pure-y %d (ranks %s), dimQv on P(V+) %s, on P(V-) %s"
          % (a, central, plus, len(Q) - plus, dx, rx, dy, ry, dv1, dv2))
print("generic dim Q_v:", sorted(set(dimQv(random_vector(Fp, g)) for _ in range(5))))
