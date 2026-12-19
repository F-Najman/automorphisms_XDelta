# Joint eigenspaces of the Atkin-Lehner group (over Q) and dim Q_v on them.
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xs = R.gens()
Q = [R(q) for q in D['quads']]
H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
def dimQv(v): return len(Q) - matrix([Hk * v for Hk in H]).rank()
ALs = D['AL']
keys = sorted(ALs)
import itertools
for signs in itertools.product([1, -1], repeat=len(keys)):
    V = (QQ^g)
    for Qd, s in zip(keys, signs):
        V = V.intersection((ALs[Qd] - s).right_kernel())
    if V.dimension() == 0: continue
    ds = sorted(set(dimQv(sum(ZZ.random_element(-9, 10)*b for b in V.basis())) for _ in range(6)))
    print(dict(zip(keys, signs)), "dim", V.dimension(), "dimQv", ds, " basis", [list(b) for b in V.basis()] if V.dimension() <= 2 else "")
