# Span of holomorphic weight-2 eta-quotient cusp forms on Gamma_0(N) with character in a given set
# of quadratic characters (square classes of prod d^{r_d}), compared with dim S_2(Gamma_Delta(N)).
# usage: sage eta.sage N s1,s2,...   (square-free representatives allowed, e.g. 44 1,11)
import sys, itertools
N = ZZ(sys.argv[1]); allowed = [ZZ(s) for s in sys.argv[2].split(',')]
divs = divisors(N); B = ZZ(sys.argv[3]) if len(sys.argv) > 3 else 8
prec = 2 * N
R = PowerSeriesRing(QQ, 'q', default_prec=prec + 5)
q = R.gen()
def eta_prod(d, prec):
    # q^{-d/24} eta(d tau) = prod (1 - q^{dn})
    return prod([1 - q**(d * n) for n in range(1, prec // d + 2)]).add_bigoh(prec)
E = {d: eta_prod(d, prec) for d in divs}
def sqclass(x):
    x = QQ(x); n = x.numerator() * x.denominator()
    return n.squarefree_part()
found = []
for r0 in itertools.product(range(-B, B + 1), repeat=len(divs) - 1):
    r = r0 + (4 - sum(r0),)
    if abs(r[-1]) > B: continue
    if sum(d * e for d, e in zip(divs, r)) % 24: continue
    if sum((N // d) * e for d, e in zip(divs, r)) % 24: continue
    s = sqclass(prod(QQ(d) ** e for d, e in zip(divs, r)))
    if s not in allowed: continue
    ok = True
    for c in divs:
        o = sum(gcd(c, d) ** 2 * e / d for d, e in zip(divs, r)) * N / (24 * gcd(c, N // c) * c)
        if o <= 0: ok = False; break
    if not ok: continue
    found.append(r)
print("N", N, "allowed", allowed, "eta quotients", len(found))
rows = []
for r in found:
    v = sum(d * e for d, e in zip(divs, r)) // 24
    f = q**v * prod(E[d] ** e for d, e in zip(divs, r))
    rows.append([f[n] for n in range(prec)])
M = matrix(QQ, rows) if rows else matrix(QQ, 0, prec)
print("rank of span:", M.rank())
