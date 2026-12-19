# Weight-two holomorphic eta quotients on Gamma_0(N) (trivial character): span inside S_2(N), and
# the cuspidal ones with equal order at every cusp (candidate denominators).  Integral points of the
# Ligozat polytope by LP branch and bound (Sage's integral_points is too slow for 9-12 divisors).
# usage: sage eta2M.sage N M   (eta quotients of level M, a multiple of N; forms of level N)
import sys
from sage.modular.etaproducts import qexp_eta
from sage.numerical.mip import MIPSolverException
N = int(sys.argv[1]); M = int(sys.argv[2]) if len(sys.argv) > 2 else N
divs = divisors(M); n = len(divs)
A = matrix(QQ, [[M / 24 * gcd(d, de)^2 / (gcd(d, M // d) * d * de) for de in divs] for d in divs])
def lp_bound(fixed, j, sense):
    p = MixedIntegerLinearProgram(maximization=(sense > 0), solver='GLPK')
    r = p.new_variable(real=True)
    for c in range(n): p.add_constraint(sum(A[c, i] * r[i] for i in range(n)) >= 0)
    p.add_constraint(sum(r[i] for i in range(n)) == 4)
    for i, v in fixed.items(): p.add_constraint(r[i] == v)
    p.set_objective(r[j])
    try: return p.solve()
    except MIPSolverException: return None
pts = []
def rec(fixed, j):
    if j == n:
        pts.append(tuple(fixed[i] for i in range(n))); return
    lo = lp_bound(fixed, j, -1)
    if lo is None: return
    hi = lp_bound(fixed, j, 1)
    for v in range(ceil(lo - 1e-9), floor(hi + 1e-9) + 1):
        fixed[j] = v; rec(fixed, j + 1); del fixed[j]
rec({}, 0)
L = []
for r in pts:
    if sum(r) != 4 or any(x < 0 for x in A * vector(QQ, r)): continue
    if sum(de*rr for de, rr in zip(divs, r)) % 24: continue
    if sum((M // de)*rr for de, rr in zip(divs, r)) % 24: continue
    if not prod(QQ(de)^rr for de, rr in zip(divs, r)).is_square(): continue
    L.append(r)
def cusp_order(r, i): return (A * vector(QQ, r))[i]
idx = M * prod(1 + 1/p for p in prime_divisors(M))
prec = int(2 * idx / 12) + 12
Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
etas = {de: Rq(qexp_eta(ZZ[['q']], prec // de + 2)(q^de).add_bigoh(prec)) for de in divs}
def qexp(r):
    f = Rq(1)
    for de, rr in zip(divs, r):
        if rr: f = f * etas[de]^rr
    return (f * q^(sum(de*rr for de, rr in zip(divs, r)) // 24)).add_bigoh(prec)
cusp = [r for r in L if all(cusp_order(r, i) > 0 for i in range(n))]
S2 = CuspForms(Gamma0(N), 2)
B = matrix(QQ, [[f[i] for i in range(prec)] for f in S2.q_expansion_basis(prec)])
S2M = CuspForms(Gamma0(M), 2)
V = matrix(QQ, [[qexp(r)[i] for i in range(prec)] for r in cusp]) if cusp else matrix(QQ, 0, prec)
print("N =", N, " divisors", divs, " #lattice points", len(pts), " #holomorphic weight-2 eta quotients", len(L), " cuspidal", len(cusp))
print("  rank of span of cuspidal eta quotients:", V.rank(), " dim S_2 =", S2.dimension(),
      " dim(span cap S_2) =", V.row_space().intersection(B.row_space()).dimension() if cusp else 0)
uni = [r for r in cusp if len(set(cusp_order(r, i) for i in range(n))) == 1]
print("  cuspidal eta quotients with equal order at all cusps:", [(dict((de, rr) for de, rr in zip(divs, r) if rr), cusp_order(r, 0)) for r in uni])
for r in sorted(cusp, key=lambda r: sum(abs(t) for t in r))[:40]:
    print("    ", dict((de, rr) for de, rr in zip(divs, r) if rr), [cusp_order(r, i) for i in range(n)])
