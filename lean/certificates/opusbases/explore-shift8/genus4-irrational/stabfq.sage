# smallest primes p for which g mod p is squarefree with all irreducible factors of degree <= 2;
# Mobius stabilizer count of the 12 roots in PGL2(F_{p^2}) (triple / cross-ratio method)
import sys, itertools
N = int(sys.argv[1]); nmax = int(sys.argv[2]) if len(sys.argv)>2 else 3
g = load("ratbranch_red_%d"%N)
disc = g.discriminant(); lc = g.leading_coefficient()
found = 0
for p in prime_range(3, 10^6):
    if lc % p == 0 or disc % p == 0: continue
    fa = g.change_ring(GF(p)).factor()
    if max(f.degree() for f,e in fa) > 2: continue
    k = GF(p^2,'a')
    rts = [r for r,e in g.change_ring(k).roots()]
    assert len(rts)==12
    def S(a,b,c): return frozenset(((x-a)*(b-c))/((x-c)*(b-a)) for x in rts if x not in (a,b,c))
    base = S(*rts[:3])
    cnt = sum(1 for tr in itertools.permutations(rts,int(3)) if S(*tr)==base)
    print("N=%d p=%d pattern %s  #Stab_{PGL2(F_{p^2})} = %d"%(N,p,sorted(f.degree() for f,e in fa),cnt))
    found += 1
    if found>=nmax: break
