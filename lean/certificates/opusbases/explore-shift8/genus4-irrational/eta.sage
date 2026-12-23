# weight-2 holomorphic cusp eta quotients of level N (Ligozat), expressed in Sage basis; tangency test
import sys, itertools
N = int(sys.argv[1])
Q, C, qs = load("can_%d"%N)
R = Q.parent(); Xs = R.gens()
G = matrix(QQ,4,4,lambda i,j: Q.derivative(Xs[i]).derivative(Xs[j]))/2
Ds = divisors(N)
idx = N*prod(1+1/p for p in prime_divisors(N))
# order at cusp with denominator c: (N/24) sum_d gcd(c,d)^2 r_d / (gcd(c,N/c) c d)
A = matrix(QQ,[[ (N/24)*gcd(c,d)^2/(gcd(c,N//c)*c*d) for d in Ds] for c in Ds])
wts = [euler_phi(gcd(c,N//c)) for c in Ds]
total = 2*idx/12
print("N=%d divisors %s, sum_c phi(gcd)*ord_c = %s"%(N,Ds,total))
sols = []
if total in ZZ:
    Ainv = A.inverse()
    # enumerate positive integer order vectors with weighted sum = total
    def comps(n, k, ws):
        if k==1:
            if n % ws[0]==0 and n//ws[0]>=1: yield [n//ws[0]]
            return
        for a in range(1, n//ws[0]+1):
            for rest in comps(n-a*ws[0], k-1, ws[1:]): yield [a]+rest
    for o in comps(ZZ(total), len(Ds), wts):
        r = Ainv*vector(QQ,o)
        if not all(x in ZZ for x in r): continue
        r = [ZZ(x) for x in r]
        if sum(r)!=4: continue
        if sum(d*x for d,x in zip(Ds,r))%24 or sum((N//d)*x for d,x in zip(Ds,r))%24: continue
        if not QQ(prod(QQ(d)^x for d,x in zip(Ds,r))).is_square(): continue
        sols.append((r,o))
print("number of weight-2 cusp eta quotients:", len(sols))
PREC=100
P.<q> = PowerSeriesRing(QQ, default_prec=PREC)
def eta_q(d):  # q^{-d/24} eta(d tau) = prod (1-q^{dn})
    return prod((1-q^(d*n)) for n in range(1, PREC//d+2)).add_bigoh(PREC)
etas = {d: eta_q(d) for d in Ds}
S = CuspForms(Gamma0(N),2); qq = [f.qexp(PREC) for f in S.basis()]
def coords(f):
    v=[]; g=f
    for i in range(4):
        c=g[i+1]; v.append(c); g=g-c*qq[i]
    ok = all(g[n]==0 for n in range(PREC))
    return vector(QQ,v), ok
Gi = G.inverse()
vecs = []
for r,o in sols:
    e = sum(d*x for d,x in zip(Ds,r))//24
    f = q^e*prod(etas[d]^x for d,x in zip(Ds,r))
    v,ok = coords(f.add_bigoh(PREC))
    assert ok
    vecs.append(v)
    tang = (v*Gi*v)==0
    print("  r =", dict(zip(Ds,r)), " ord at cusps", dict(zip(Ds,o)), " = ", list(v), " tangent hyperplane:", tang)
if vecs:
    print("span of eta quotients has dim", matrix(vecs).rank())
