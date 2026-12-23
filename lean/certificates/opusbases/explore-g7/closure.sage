# Canonical-subspace closure: starting from canonical points, generate subspaces of points (column
# vectors) by linear operations that commute with every automorphism, and report how they sit in the
# isotypic decomposition of the modular group.  usage: sage closure.sage N "v1;v2;..."  (seed points)
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
K = QQ if D['Sh'] is None or D['Sh'].base_ring() is QQ else D['Sh'].base_ring()
R = PolynomialRing(K, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]
H = [matrix(K, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
nq = len(Q)
V = K^g
seeds = [V([QQ(t) for t in s.split(',')]) for s in sys.argv[2].split(';')] if len(sys.argv) > 2 else []
def polar_forms(U, Qsub=None):
    """span of the linear forms H_q u (u in U, q in Qsub), as row vectors"""
    Qsub = Qsub if Qsub is not None else identity_matrix(K, nq)
    rows = []
    for c in Qsub.rows():
        Hc = sum(ci*h for ci, h in zip(c, H))
        rows += [Hc*u for u in U.basis()]
    return V.subspace(rows)
def Q_sing(U):
    """quadrics singular along U: coefficient vectors c with (sum c_k H_k) u = 0 for u in U"""
    if U.dimension() == 0: return identity_matrix(K, nq)
    M = matrix(K, [vector(K, sum([list(h*u) for u in U.basis()], [])) for h in H])
    return M.left_kernel().basis_matrix()
def Q_contain(U):
    """quadrics containing U (vanishing identically on U)"""
    B = U.basis()
    rows = []
    for h in H:
        rows.append(vector(K, [B[i]*h*B[j] for i in range(len(B)) for j in range(i, len(B))]))
    return matrix(K, rows).left_kernel().basis_matrix()
def zero_set(W):  # forms -> points
    return W.basis_matrix().right_kernel() if W.dimension() > 0 else V
def ann(U):       # points -> forms
    return U.basis_matrix().right_kernel() if U.dimension() > 0 else V
found = {}
def add(U, name):
    U = V.subspace(U.basis())
    if U.dimension() in (0, g): return False
    key = tuple(U.echelonized_basis_matrix().list())
    if key in found: return False
    found[key] = (U, name); return True
for i, s in enumerate(seeds): add(V.subspace([s]), "seed%d" % i)
for rnd in range(3):
    items = list(found.values())
    for U, name in items:
        add(zero_set(polar_forms(U)), "Z(pol %s)" % name)
        Qc = Q_contain(U)
        if Qc.nrows() > 0: add(zero_set(polar_forms(U, Qc)), "Z(pol_{Q>%s} %s)" % (name, name))
        Qs = Q_sing(U)
        if 0 < Qs.nrows() < nq:
            common = block_matrix([[sum(ci*h for ci, h in zip(c, H))] for c in Qs.rows()]).right_kernel()
            add(common, "vert(Q_sing %s)" % name)
    items = list(found.values())
    for (U1, n1), (U2, n2) in itertools.combinations(items, 2):
        add(U1 + U2, "(%s)+(%s)" % (n1, n2)); add(U1.intersection(U2), "(%s)&(%s)" % (n1, n2))
    if len(found) > 60: break
# isotypic decomposition for the AL group (+ shift, ignored here)
AL = D['AL']; keys = sorted(AL)
iso = {}
for signs in itertools.product([1, -1], repeat=len(keys)):
    E = V
    for Qd, sg in zip(keys, signs): E = E.intersection((AL[Qd].change_ring(K) - sg).right_kernel())
    if E.dimension() > 0: iso[signs] = E
print("isotypic pieces (AL signs %s): %s" % (keys, {k: E.dimension() for k, E in iso.items()}))
for key, (U, name) in sorted(found.items(), key=lambda t: t[1][0].dimension()):
    dec = {k: U.intersection(E).dimension() for k, E in iso.items()}
    print("dim %d  %s   pieces %s" % (U.dimension(), name[:90], dec))
