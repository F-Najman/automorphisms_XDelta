# Explicit expressions of (multiples of) the canonical coordinates as QQ-combinations of holomorphic eta quotients.
# N=45: x_i (weight 2).  N=34: x_i*x_j (weight 4).  N=57: x_0^2*x_i (weight 6).  Output: eta_combos.txt
import sys
from sage.modular.etaproducts import qexp_eta
out = open("eta_combos.txt", "w")
def run(N, k, vecs, targets_desc, make_targets):
    divs = divisors(N)
    def cusp_order(r, d):
        return N / 24 * sum(gcd(d, de)^2 * rr / (gcd(d, N // d) * d * de) for de, rr in zip(divs, r))
    n = len(divs)
    Pol = Polyhedron(ieqs=[[0] + [N / 24 * gcd(d, de)^2 / (gcd(d, N // d) * d * de) for de in divs] for d in divs], eqns=[[-2*k] + [1]*n], base_ring=QQ)
    L = []
    for r in Pol.integral_points():
        r = tuple(int(t) for t in r)
        if sum(de*rr for de, rr in zip(divs, r)) % 24 or sum((N // de)*rr for de, rr in zip(divs, r)) % 24: continue
        if not prod(QQ(de)^rr for de, rr in zip(divs, r)).is_square(): continue
        L.append(r)
    idx = N * prod(1 + 1/p for p in prime_divisors(N))
    prec = int(k * idx / 12) + 30
    Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
    etas = {de: Rq(qexp_eta(ZZ[['q']], prec // de + 2)(q^de).add_bigoh(prec)) for de in divs}
    def qexp(r):
        f = Rq(1)
        for de, rr in zip(divs, r):
            if rr: f = f * etas[de]^rr
        return (f * q^(sum(de*rr for de, rr in zip(divs, r)) // 24)).add_bigoh(prec)
    # order the eta quotients: small exponents first; greedy basis
    L.sort(key=lambda r: (max(abs(t) for t in r), sum(abs(t) for t in r), r))
    rows = []; basis = []; Mat = matrix(QQ, 0, prec)
    for r in L:
        v = vector(QQ, [qexp(r)[i] for i in range(prec)])
        M2 = Mat.stack(v)
        if M2.rank() > Mat.rank():
            Mat = M2; basis.append(r)
    S = CuspForms(Gamma0(N), 2)
    B = [f.q_expansion(prec) for f in S.basis()]
    xs = [sum(c*b for c, b in zip(v, B)) for v in vecs]
    out.write("LEVEL %d  WEIGHT %d  divisors %s  #holomorphic eta quotients %d  rank %d  (q-precision %d)\n" % (N, k, divs, len(L), Mat.rank(), prec))
    out.write("  selected basis (exponent vectors r_d, d | N in the order above):\n")
    for i, r in enumerate(basis): out.write("    E%d = %s\n" % (i, list(r)))
    for name, f in make_targets(xs):
        v = vector(QQ, [f[i] for i in range(prec)])
        c = Mat.solve_left(v)
        out.write("  %s = %s\n" % (name, " + ".join("(%s)*E%d" % (cc, i) for i, cc in enumerate(c) if cc != 0)))
        print("N =", N, "weight", k, ":", name, "uses", sum(1 for cc in c if cc != 0), "eta quotients; max coefficient height", max(max(abs(cc.numerator()), cc.denominator()) for cc in c))
    out.write("\n"); out.flush()
run(45, 2, [(1,-1,2), (1,1,0), (1,-1,-4)], "x_i", lambda xs: [("x%d" % i, xs[i]) for i in range(3)])
run(34, 4, [(1,1,0), (1,1,-2), (1,-3,0)], "x_i*x_j", lambda xs: [("x%d*x%d" % (i, j), xs[i]*xs[j]) for i in range(3) for j in range(i, 3)])
run(57, 6, [(1,-2,-1,2,-3), (1,0,1,-2,3), (1,0,1,0,-1), (0,1,0,-1,-1), (1,0,-5,-2,3)], "x_0^2*x_i", lambda xs: [("x0^2*x%d" % i, xs[0]^2*xs[i]) for i in range(5)])
out.close()
