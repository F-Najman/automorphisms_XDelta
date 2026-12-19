# The modular automorphism group as a linear group on H^0(K) over F_p; element statistics.
# usage: sage group.sage N [p]
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1]); p = ZZ(sys.argv[2]) if len(sys.argv) > 2 else 97
D = load(os.path.join(here, 'data_%d.sobj' % N))
g = D['g']; Fp = GF(p)
def red(A):
    K = A.base_ring()
    if K is QQ: return A.change_ring(Fp)
    # cyclotomic field: choose an embedding zeta -> root in F_p
    z = K.gen(); f = z.minpoly()
    r = f.change_ring(Fp).roots()[0][0]
    return matrix(Fp, [[sum(Fp(c)*r**i for i, c in enumerate(a.list())) for a in row] for row in A.rows()])
gens = [red(W) for W in D['AL'].values()] + ([red(D['Sh'])] if D['Sh'] is not None else [])
for A in gens: A.set_immutable()
G = set(); frontier = [identity_matrix(Fp, g)]; frontier[0].set_immutable(); G.add(frontier[0])
while frontier:
    nf = []
    for A in frontier:
        for B in gens:
            C = A*B; C.set_immutable()
            if C not in G: G.add(C); nf.append(C)
    frontier = nf
print("N", N, "p", p, "|G| (linear) =", len(G))
from collections import Counter
stats = Counter()
for A in G:
    o = A.multiplicative_order()
    fix = (A - 1).right_kernel().dimension()
    stats[(o, fix, A.trace())] += 1
for k in sorted(stats): print("  order %d, dim fixed differentials (quotient genus) %d, trace %s : %d elements" % (k[0], k[1], k[2], stats[k]))
save([A for A in G], os.path.join(here, 'G_%d_%d.sobj' % (N, p)))
