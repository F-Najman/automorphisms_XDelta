"""Numerical targets only. Recompute with Sage's Python.
The canonical parameter is x=g/f, and y=q(dx/dq)/f.
Cross ratios are checked for a single good split prime in each case.
"""
from sage.all import CuspForms, Gamma0, QQ, PolynomialRing, GF, prime_range
from itertools import permutations

def cross(a,b,c,z):
    return ((z-a)*(b-c))/((z-c)*(b-a))

def size(roots):
    triples=list(permutations(roots,3))
    def key(t):
        return frozenset(cross(*t,z) for z in roots if z not in t)
    first=key(triples[0])
    return sum(key(t)==first for t in triples)

print('N','F_ascending','p','roots_mod_p','PGL2_size_mod_p',sep='\t')
for N,expected in [(22,2),(23,1),(26,2),(28,6),(29,1),(31,1),(50,2)]:
    f,g=CuspForms(Gamma0(N),2).q_expansion_basis(90)
    q=f.parent().gen()
    assert f.valuation()==1 and g.valuation()==2
    x=g/f
    y=q*x.derivative()/f
    rem=y*y
    co=[]
    for j in range(7):
        a=rem[j]
        co.append(a)
        rem-=a*x**j
    assert rem.add_bigoh(80).is_zero()
    P=PolynomialRing(QQ,'x')(co)
    assert P.degree()==6 and P.is_squarefree()
    for p in prime_range(7,30000):
        if any(c.denominator()%p==0 for c in co):continue
        roots=sorted(P.change_ring(GF(p)).roots(multiplicities=False))
        if len(roots)==6 and size(roots)==expected:
            print(N,','.join(map(str,co)),p,','.join(map(str,roots)),expected,sep='\t',flush=True)
            break
    else: raise ValueError(N)
