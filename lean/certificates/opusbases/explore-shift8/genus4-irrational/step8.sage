import sys
from collections import Counter
N = int(sys.argv[1])
g, M = load("ratbranch_%d"%N)
print("disc factor:", factor(g.discriminant()))
print("irreducible over Q:", g.is_irreducible())
cnt = Counter(); split = []
gp = pari(g)
for p in prime_range(3, int(sys.argv[2]) if len(sys.argv)>2 else 200000):
    if g.leading_coefficient()%p==0 or g.discriminant()%p==0: continue
    fa = gp.factormod(p)
    degs = tuple(sorted(int(d) for d in pari('[poldegree(x) | x <- %s[,1]~]'%fa) for _ in range(1))) if False else None
    F_ = g.change_ring(GF(p)).factor()
    pat = tuple(sorted(sum([[f.degree()]*e for f,e in F_],[])))
    cnt[pat]+=1
    if pat == (1,)*12: split.append(p)
tot = sum(cnt.values())
print("primes counted:", tot)
for pat,c in cnt.most_common(40): print("  ", pat, c, "%.5f"%(c/tot))
print("completely split primes:", split[:20], " count", len(split))
