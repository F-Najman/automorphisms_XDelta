import itertools, sys
N = int(sys.argv[1]); B = int(sys.argv[2]) if len(sys.argv)>2 else 6
PREC = 60
divs = divisors(N)
R.<q> = PowerSeriesRing(QQ, default_prec=PREC+5)
def etaprod_qexp(r):
    # q^{sum d r_d /24} prod (1-q^{dn})^{r_d}
    s = sum(d*r[i] for i,d in enumerate(divs))
    assert s % 24 == 0
    f = R(1)
    for i,d in enumerate(divs):
        if r[i]==0: continue
        e = prod((1-q^(d*n)) for n in range(1, PREC//d+2)).add_bigoh(PREC+5)
        f = f * e^r[i]
    return (q^(s//24)*f).add_bigoh(PREC)
def cusp_orders(r):
    out=[]
    for c in divs:
        val = sum(gcd(c,d)^2*r[i]/(d) for i,d in enumerate(divs))*N/(24*gcd(c,N//c)*c)
        out.append(val)
    return out
found = {}
for r in itertools.product(range(-B,B+1), repeat=len(divs)):
    if sum(r)!=4: continue
    if sum(d*r[i] for i,d in enumerate(divs)) % 24: continue
    if sum((N//d)*r[i] for i,d in enumerate(divs)) % 24: continue
    o = cusp_orders(r)
    if min(o) <= 0: continue
    s = prod(QQ(d)^r[i] for i,d in enumerate(divs))
    sf = s.numerator()*s.denominator()
    sqf = sf.squarefree_part()
    found.setdefault(sqf, []).append((r,o))
for k,v in found.items():
    print("squarefree part of s:", k, " #eta quotients:", len(v))
    for r,o in sorted(v, key=lambda x: sum(abs(a) for a in x[0]))[:6]:
        print("   r=",dict(zip(divs,r)), "orders", o, etaprod_qexp(r).add_bigoh(10))
# span check
for k,v in found.items():
    M = matrix(QQ, [etaprod_qexp(r).padded_list(PREC) for r,o in v])
    print("sqf", k, "span dim of cuspidal eta quotients:", M.rank())
