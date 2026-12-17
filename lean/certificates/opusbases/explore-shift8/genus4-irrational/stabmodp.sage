# F_p Mobius stabilizer count of the root set of g mod p (g split, squarefree mod p), via triples
import sys, itertools
def stab_count(g, p):
    k = GF(p)
    gp = g.change_ring(k)
    assert gp.degree()==g.degree()
    rts = [r for r,e in gp.roots()]
    assert len(rts)==g.degree(), "not split"
    def S(a,b,c):
        return frozenset(((x-a)*(b-c))/((x-c)*(b-a)) for x in rts if x not in (a,b,c))
    base = S(*rts[:3])
    cnt = 0
    for tr in itertools.permutations(rts, int(3)):
        if S(*tr)==base: cnt+=1
    return cnt
if __name__=="__main__" or True:
    N = int(sys.argv[1]); primes = [int(x) for x in sys.argv[2].split(',')]
    g = load("ratbranch_red_%d"%N)
    for p in primes:
        print("N=%d p=%d  #Stab_{PGL2(F_p)}(roots of g mod p) = %d"%(N,p,stab_count(g,p)))
