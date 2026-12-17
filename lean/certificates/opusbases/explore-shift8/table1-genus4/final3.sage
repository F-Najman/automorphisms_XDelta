import itertools
PREC = 160
K.<z> = CyclotomicField(20)
z5 = z^4
phi = (1 + (2*z5^1+2*z5^4+1))/2   # sqrt5 = 1+2(z5+z5^4)
assert phi^2 == phi+1
R.<q> = PowerSeriesRing(K, default_prec=PREC)
D = DirichletGroup(25, K)
chi = [c for c in D if c.order()==5 and c(2)==z5][0]
xs = [R([K(c) for c in CuspForms(chi^k,2).q_expansion_basis(PREC)[0].padded_list(PREC)], PREC) for k in [1,2,3,4]]
x0,x1,x2,x3 = xs
for k in range(4): print("x%d = f_{chi^%d} ="%(k,k+1), xs[k].add_bigoh(8))
print("quadric x0x3=x1x2:", x0*x3 == x1*x2)
c1 = -z^6 + 2*z^4 - z^2; c2 = z^6 - 2*z^4 + 2*z^2 - 1; c3 = -z^2
print("cubic c1 x0x1^2 + x0^2x2 + c2 x2^2x3 + c3 x1x3^2 = 0:", c1*x0*x1^2 + x0^2*x2 + c2*x2^2*x3 + c3*x1*x3^2 == 0)
for e in range(5):
    for s in [1,-1]:
        for m in range(-4,5):
            if c1 == s*z5^e*phi^m: print("c1 = %d*z5^%d*phi^%d"%(s,e,m))
            if c2 == s*z5^e*phi^m: print("c2 = %d*z5^%d*phi^%d"%(s,e,m))
            if c3 == s*z5^e*phi^m: print("c3 = %d*z5^%d*phi^%d"%(s,e,m))
# search diagonal rescalings d = (zeta5^k * phi^e) with d0 d3 = d1 d2, making all cubic coefficients in Q(sqrt5)
best = []
for ks in itertools.product(range(5), repeat=3):
    for es in itertools.product(range(-2,3), repeat=3):
        d0 = 1; d1 = z5^ks[0]*phi^es[0]; d2 = z5^ks[1]*phi^es[1]; d3 = d1*d2/d0
        # also allow extra free: d3 determined. coefficients
        co = [c1*d0*d1^2, d0^2*d2, c2*d2^2*d3, c3*d1*d3^2]
        lam = co[1]
        co = [c/lam for c in co]
        if all(c.minpoly().degree()<=2 and c == c.conjugate() if False else c in [phi^j*s for j in range(-6,7) for s in [1,-1]] for c in co):
            best.append((ks, es, co))
print("#real models found:", len(best))
seen=set()
for ks,es,co in best[:40]:
    key = tuple(str(c) for c in co)
    if key in seen: continue
    seen.add(key)
    print(ks, es, [c.minpoly() for c in co], [ [ (s,j) for j in range(-6,7) for s in [1,-1] if c==s*phi^j][0] for c in co])
