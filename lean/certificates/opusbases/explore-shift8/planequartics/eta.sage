# Holomorphic eta quotients on Gamma_0(M) with trivial character, weights 2,4,6; spans versus S_2(N).
# usage: sage eta.sage N [M]   (M a multiple of N: eta quotients of level M, forms of level N; default M = N)
import sys
from sage.modular.etaproducts import qexp_eta
N = int(sys.argv[1]); M = int(sys.argv[2]) if len(sys.argv) > 2 else N
divs = divisors(M)
def cusp_order(r, d):
    # order of vanishing at a cusp of denominator d, in the local uniformiser
    return M / 24 * sum(gcd(d, de)^2 * rr / (gcd(d, M // d) * d * de) for de, rr in zip(divs, r))
def eta_quotients(k, cuspidal=False):
    n = len(divs)
    eqns = [[-2*k] + [1]*n]
    ieqs = []
    for d in divs:
        ieqs.append([0] + [M / 24 * gcd(d, de)^2 / (gcd(d, M // d) * d * de) for de in divs])
    Pol = Polyhedron(ieqs=ieqs, eqns=eqns, base_ring=QQ)
    out = []
    for r in Pol.integral_points():
        r = tuple(int(t) for t in r)
        if sum(de*rr for de, rr in zip(divs, r)) % 24: continue
        if sum((M // de)*rr for de, rr in zip(divs, r)) % 24: continue
        s = prod(QQ(de)^rr for de, rr in zip(divs, r))
        if k % 2: s = -s
        if not s.is_square(): continue
        out.append(r)
    return out
def qexp(r, prec):
    Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
    f = Rq(1)
    for de, rr in zip(divs, r):
        if rr == 0: continue
        fac = Rq(qexp_eta(ZZ[['q']], prec // de + 2)(q^de).add_bigoh(prec))
        f = f * fac^rr
    sh = sum(de*rr for de, rr in zip(divs, r)) // 24
    return (f * q^sh).add_bigoh(prec)
def vec(f, prec): return [f[i] for i in range(prec)]
idx = M * prod(1 + 1/p for p in prime_divisors(M))
print("level N =", N, " eta level M =", M, " divisors", divs, " index", idx)
S2 = CuspForms(Gamma0(N), 2)
for k in (2, 4, 6):
    prec = int(k * idx / 12) + 12
    L = eta_quotients(k)
    V = matrix(QQ, [vec(qexp(r, prec), prec) for r in L]) if L else matrix(QQ, 0, prec)
    Mk = ModularForms(Gamma0(M), k)
    ncusp = sum(1 for r in L if all(cusp_order(r, d) > 0 for d in divs))
    print("weight", k, ": #holomorphic eta quotients =", len(L), "(cuspidal: %d)" % ncusp, " rank of span =", V.rank(), " dim M_k(%d) =" % M, Mk.dimension(), " dim S_k =", Mk.cuspidal_subspace().dimension())
    if len(L) <= 12:
        for r in L: print("      exponents", dict((de, rr) for de, rr in zip(divs, r) if rr), " orders at cusps", [cusp_order(r, d) for d in divs])
    # is h*S_2(N) inside the span for some h in M_{k-2}(Gamma0(M))?
    xs = [f.q_expansion(prec) for f in S2.basis()]
    if k == 2:
        hs = [xs[0].parent()(1)]
    else:
        hs = [h.add_bigoh(prec) for h in ModularForms(Gamma0(M), k - 2).q_expansion_basis(prec)]
    E = V.row_space()
    Eb = E.basis_matrix()
    # unknowns c_j ; condition: for every i, sum_j c_j (h_j x_i) in E.  Work modulo E: quotient map.
    if Eb.nrows() == 0:
        print("      no eta quotients: no h"); continue
    piv = Eb.pivots(); nonpiv = [i for i in range(prec) if i not in piv]
    def reduce_mod_E(v):
        v = vector(QQ, v)
        for row, p in zip(Eb.rows(), piv):
            v = v - v[p] * row
        return [v[i] for i in nonpiv]
    rows = []
    for h in hs:
        row = []
        for xi in xs:
            row += reduce_mod_E(vec(h * xi, prec))
        rows.append(row)
    K = matrix(QQ, rows).left_kernel()
    print("      space of h in M_%d(%d) with h*S_2(%d) inside span(eta quotients of weight %d): dimension" % (k - 2, M, N, k), K.dimension(), " (dim M_%d = %d)" % (k - 2, len(hs)))
    if k == 2:
        inside = [reduce_mod_E(vec(xi, prec)) == [0]*len(nonpiv) for xi in xs]
        print("      which basis elements of S_2(%d) lie in the span:" % N, inside, "  dim(S_2 cap span) =", (E.intersection(matrix(QQ, [vec(xi, prec) for xi in xs]).row_space())).dimension())
    elif K.dimension() > 0 and K.dimension() <= 3:
        for c in K.basis():
            h = sum(cj * hj for cj, hj in zip(c, hs)); print("        h =", h.add_bigoh(8))
    sys.stdout.flush()
