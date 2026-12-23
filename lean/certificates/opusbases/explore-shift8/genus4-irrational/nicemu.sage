# search for simple descent maps mu (t -> u) with small rational g
import sys, itertools
N = int(sys.argv[1])
F,ft,fw,Y,H,acts = load("final_%d"%N)
K = ft.base_ring(); s = K.gen(); sig = K.automorphisms()[1]
def sfun(x): return (H[0,0]*sig(x)+H[0,1])/(H[1,0]*sig(x)+H[1,1])
# small-height fixed points of s
fps = set()
for den in range(1,7):
    for a in range(-8,9):
        for b in range(-8,9):
            x = (a + b*s)/den
            if H[1,0]*sig(x)+H[1,1] != 0 and sfun(x) == x: fps.add(x)
fps = sorted(fps, key=lambda z: (z.denominator(), abs(z[0])+abs(z[1])))
print(len(fps), "fixed points, e.g.", fps[:10])
Ru.<u> = K[]
Zu.<U> = ZZ[]
res = []
cand = fps[:10]
for (x1,x2,x3) in itertools.permutations(cand, int(3)):
    M = matrix(K,[[x2-x3, -x1*(x2-x3)],[x2-x1, -x3*(x2-x1)]])
    a,b,c,d = M.inverse().list()
    g = sum(ft[i]*(a*u+b)^i*(c*u+d)^(12-i) for i in range(13))
    g = g/g.leading_coefficient()
    gq = [QQ(cc) for cc in g.list()]
    den = lcm([cc.denominator() for cc in gq]); gz = [ZZ(cc*den) for cc in gq]; cg = gcd(gz); gz = [cc//cg for cc in gz]
    res.append(((abs(gz[-1]), max(abs(cc) for cc in gz)), (x1,x2,x3), Zu(gz), M))
res.sort(key=lambda r: (r[0][0]!=1, r[0][1]))
for r in res[:5]:
    print(r[0], " fixed pts", r[1], " g =", r[2])
best = res[0]
Mi = best[3].inverse(); Mi = Mi/[c for c in Mi.list() if c!=0][0]
print("BEST: t = (a u+b)/(c u+d) with", Mi.list(), "; u =", best[3].list())
save((best[2], Mi), "nicemodel_%d"%N)
