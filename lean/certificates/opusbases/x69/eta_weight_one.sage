prec = 150
R.<q> = PowerSeriesRing(QQ, default_prec=prec)
N = 69
divs = divisors(N)
def etaprod(r):
    # r dict d->exp ; returns q-series of prod eta(d tau)^r_d, requires integral q-order
    o = sum(d*r[d] for d in divs)
    assert o % 24 == 0
    f = R(1)
    for d in divs:
        if r[d] != 0:
            e = R(prod([(1 - q^(d*n)) for n in range(1, prec//d + 2)]).add_bigoh(prec))
            f = f * e^r[d]
    return q^(o//24) * f
def order_at_cusp(r, c):
    # order at cusp 1/c (c | N), in local parameter, Ligozat
    return N/24 * sum(gcd(c,d)^2 * r[d] / (gcd(c, N//c) * c * d) for d in divs)
found = []
B = 6
import itertools
for ex in itertools.product(range(-B, B+1), repeat=4):
    if sum(ex) != 2: continue
    r = dict(zip(divs, ex))
    if sum(d*r[d] for d in divs) % 24: continue
    if sum((N//d)*r[d] for d in divs) % 24: continue
    ords = [order_at_cusp(r, c) for c in divs]
    if min(ords) < 0: continue
    s = prod(d^abs(r[d]) for d in divs)
    D = (-1)*s
    found.append((ex, ords, D.squarefree_part()))
for f in found: print(f)
