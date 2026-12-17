# final rational branch models: exact check, discriminant, AL action in u, smallest split primes, F_p counts
import sys, itertools, subprocess
load("stabmodp_lib.sage")
N = int(sys.argv[1])
F,ft,fw,Y,H,acts = load("final_%d"%N)
K = ft.base_ring(); s = K.gen(); Rtw = F.parent(); t,w = Rtw.gens()
if N==61:
    g, Mt = load("model61_lc5")
else:
    g, Mt = load("nicemodel_%d"%N)
Zu = PolynomialRing(ZZ,'u'); g = Zu(g.list()); u = Zu.gen()
a,b,c,d = Mt.list()
Ru.<uu> = K[]
chk = sum(ft[i]*(a*uu+b)^i*(c*uu+d)^(12-i) for i in range(13))
ratio = chk.leading_coefficient()/g.leading_coefficient()
print("N=%d: t = (a u + b)/(c u + d), [a,b,c,d] = %s"%(N, Mt.list()))
Mi = Mt.inverse(); Mi = Mi/[x for x in Mi.list() if x!=0][0]
print("   u = (%s)"%Mi.list())
print("   exact: (c u+d)^12 disc_w F(t(u)) == const*g(u):", chk.list() == [ratio*x for x in g.list()], " const =", ratio)
print("   g(u) =", g)
print("   disc(g) =", factor(g.discriminant()))
lc = g.leading_coefficient()
X = Zu.gen()
G = Zu(sum(g[i]*lc^(11-i)*X^i for i in range(13)))
print("   monic integral G(u) = lc^11 g(u/lc):", G, G.is_monic())
for k,(tn,wn) in acts.items():
    if tn.numerator().degree(w)>0 or tn.denominator().degree(w)>0: continue
    nn = tn.numerator(); dd = tn.denominator()
    m = matrix(K,[[nn.monomial_coefficient(t), nn.constant_coefficient()],[dd.monomial_coefficient(t), dd.constant_coefficient()]])
    mu = Mi*m*Mt; mu = mu/[x for x in mu.list() if x!=0][0]
    print("   %s acts on u by %s"%(k, mu.list()))
args = None
out = []
sp = {38:[59699,947377],44:[617,2137],61:[3112295429]}[N]


for p in sp[:3]:
    print("   p=%d: #Stab_{PGL2(F_p)} = %d"%(p, stab_count(g,p)))
save((g, G, Mt), "finalmodel_%d"%N)
