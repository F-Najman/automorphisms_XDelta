import itertools
def stab_count(g, p):
    k = GF(p)
    gp = g.change_ring(k)
    assert gp.degree()==g.degree()
    rts = [r for r,e in gp.roots()]
    assert len(rts)==g.degree(), "not split"
    def S(a,b,c):
        return frozenset(((x-a)*(b-c))/((x-c)*(b-a)) for x in rts if x not in (a,b,c))
    base = S(*rts[:3])
    return sum(1 for tr in itertools.permutations(rts, int(3)) if S(*tr)==base)
