# rational model of the t-branch polynomial via descent; search small-height version
import sys, itertools
load("lib.sage")
N = int(sys.argv[1])
swapname = {38:"w19",44:"w44",61:"w61"}[N]
D = setup(N)
F = D['F']; t=D['t']; w=D['w']; K=D['K']; Y=D['Y']; sK = K.gen()
sig = K.automorphisms()[1]
y1b = vector(K,[sig(c) for c in Y[1]])
kap = [Y[2][i]/y1b[i] for i in range(4) if y1b[i]!=0][0]
Kx.<x> = K[]
ft = Kx(F.discriminant(w).univariate_polynomial().list())
tn,wn = mobius_of(D, D['ops'][swapname])
hn = tn.numerator(); hd = tn.denominator()
H = matrix(K,[[hn.monomial_coefficient(w), hn.constant_coefficient()],[hd.monomial_coefficient(w), hd.constant_coefficient()]])*matrix(K,[[kap,0],[0,1]])
A_,B_,C_,D_ = H.list()
Rpq.<p,q> = QQ[]
RpqK = Rpq.change_ring(K)
X_ = RpqK(p) + sK*RpqK(q); Xb = RpqK(p) - sK*RpqK(q)
eq = C_*X_*Xb + D_*X_ - A_*Xb - B_
g0 = Rpq(eq.map_coefficients(lambda z: z[0]))
Cn = Conic(QQ, g0.homogenize('z'))
par, inv = Cn.parametrization()
pts = []
for a in range(-4,5):
    for b in range(0,5):
        if gcd(a,b)!=1: continue
        P_ = par([a,b])
        if P_[2]==0: continue
        xx = P_[0]/P_[2] + sK*P_[1]/P_[2]
        if xx not in pts: pts.append(xx)
print(len(pts),"fixed points of s in K, e.g.", pts[:6])
def ratmodel(x1,x2,x3):
    # mu: x1->0, x2->1, x3->inf
    M = matrix(K,[[x2-x3, -x1*(x2-x3)],[x2-x1, -x3*(x2-x1)]])
    Mi = M.inverse()
    a,b,c,d = Mi.list()
    Ru.<u> = K[]
    g = sum(ft[i]*(a*u+b)^i*(c*u+d)^(12-i) for i in range(13))
    g = g/g.leading_coefficient() if g.leading_coefficient()!=0 else g
    return g, M
best = None
for (x1,x2,x3) in itertools.permutations(pts[:9], int(3)):
    g, M = ratmodel(x1,x2,x3)
    if not all(c in QQ for c in g.list()): 
        print("not rational?!"); break
    gq = PolynomialRing(QQ,'u')([QQ(c) for c in g.list()])
    den = lcm([c.denominator() for c in gq.list()]); gz = (gq*den); gz = gz/gcd([ZZ(c) for c in gz.list()])
    lc = abs(gz.leading_coefficient())
    # monic version: lc^11 * gz(u/lc)/lc  -> coefficients
    h = max(abs(c) for c in gz.list())
    score = (lc, h)
    if best is None or score < best[0]:
        best = (score, gz, M, (x1,x2,x3))
print("best: lead coeff", best[0][0], " height", best[0][1])
print("g(u) =", best[1])
print("mu (t -> u) =", best[2].list(), " from fixed points", best[3])
save((best[1], best[2]), "ratbranch_%d"%N)
