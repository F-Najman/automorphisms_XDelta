import sys
for N,fn in [(44,"final2_44"),(61,"final2_61"),(61,"ratbranch_red_61")]:
    d = load(fn)
    g = d[0] if isinstance(d,tuple) else d
    R2.<X,Z> = ZZ[]
    G = sum(c*X^i*Z^(12-i) for i,c in enumerate(g.list()))
    vals = []
    B = 60
    for a in range(-B,B+1):
        for b in range(0,B+1):
            if gcd(a,b)!=1: continue
            v = G(a,b)
            vals.append((abs(v),a,b,v))
    vals.sort()
    print(N, fn, "lc", g.leading_coefficient(), " smallest |G(a,b)|:", vals[:6])
