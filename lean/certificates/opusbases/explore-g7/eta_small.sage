# Cheap eta search for levels with many divisors: exponents r_d in {-1,0,1,2}, sum 4 (weight 2),
# Ligozat conditions, cuspidal; then the span inside S_2(N).   usage: sage eta_small.sage N
import sys, itertools
import numpy as np
from sage.modular.etaproducts import qexp_eta
N = int(sys.argv[1]); divs = divisors(N); n = len(divs)
A = matrix(QQ, [[N / 24 * gcd(d, de)^2 / (gcd(d, N // d) * d * de) for de in divs] for d in divs])
den = lcm([c.denominator() for c in A.list()])
Ai = np.array((A * den).change_ring(ZZ).rows(), dtype=np.int64)
vals = np.array([-1, 0, 1, 2], dtype=np.int64)
grid = np.array(np.meshgrid(*([vals]*n), indexing='ij')).reshape(n, -1).T
grid = grid[grid.sum(axis=1) == 4]
ords = grid @ Ai.T
ok = (ords > 0).all(axis=1)
grid = grid[ok]
dv = np.array(divs, dtype=np.int64)
grid = grid[((grid @ dv) % 24 == 0) & ((grid @ (N // dv)) % 24 == 0)]
L = [tuple(int(t) for t in r) for r in grid if prod(QQ(d)**int(e) for d, e in zip(divs, r)).is_square()]
idx = N * prod(1 + 1/p for p in prime_divisors(N))
prec = int(2 * idx / 12) + 12
Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
etas = {de: Rq(qexp_eta(ZZ[['q']], prec // de + 2)(q^de).add_bigoh(prec)) for de in divs}
def qexp(r):
    f = Rq(1)
    for de, rr in zip(divs, r):
        if rr: f = f * etas[de]^rr
    return (f * q^(sum(de*rr for de, rr in zip(divs, r)) // 24)).add_bigoh(prec)
S2 = CuspForms(Gamma0(N), 2)
B = matrix(QQ, [[f[i] for i in range(prec)] for f in S2.q_expansion_basis(prec)])
V = matrix(QQ, [[qexp(r)[i] for i in range(prec)] for r in L]) if L else matrix(QQ, 0, prec)
print("N =", N, ": cuspidal weight-2 eta quotients with exponents in {-1,0,1,2}:", len(L), " span", V.rank(), " dim S_2 =", S2.dimension(),
      " dim(span cap S_2) =", V.row_space().intersection(B.row_space()).dimension() if L else 0)
uni = [r for r in L if len(set((A*vector(QQ, r)).list())) == 1]
print("  with equal order at all cusps:", [dict((d, e) for d, e in zip(divs, r) if e) for r in uni])
for r in L[:12]: print("    ", dict((d, e) for d, e in zip(divs, r) if e))
