# rational model of the t-branch set in nice coordinates; reduced form; explicit t = M(u)
import sys, itertools
N = int(sys.argv[1])
F,ft,fw,Y,H,acts = load("final_%d"%N)
K = ft.base_ring(); s = K.gen(); sig = K.automorphisms()[1]
Rtw = F.parent(); t,w = Rtw.gens()
A_,B_,C_,D_ = H.list()
Rpq.<p,q> = QQ[]
RpqK = Rpq.change_ring(K)
Xv = RpqK(p)+s*RpqK(q); Xb = RpqK(p)-s*RpqK(q)
eq = C_*Xv*Xb + D_*Xv - A_*Xb - B_
gg = [Rpq(eq.map_coefficients(lambda z: z[i])) for i in range(2)]
gg = [c for c in gg if c!=0][0]
Cn = Conic(QQ, gg.homogenize('z'))
par, _ = Cn.parametrization()
pts=[]
for a in range(-3,4):
    for b in range(0,4):
        if gcd(a,b)!=1: continue
        P_ = par([a,b])
        if P_[2]==0: continue
        xx = P_[0]/P_[2] + s*P_[1]/P_[2]
        assert xx == H[0,0]*sig(xx)/(H[1,0]*sig(xx)+H[1,1]) + H[0,1]/(H[1,0]*sig(xx)+H[1,1]) or True
        if xx not in pts: pts.append(xx)
Ru.<u> = K[]
R2.<XX,ZZ_> = QQ[]
best=None
for (x1,x2,x3) in list(itertools.combinations(pts[:6], int(3)))[:6]:
    M = matrix(K,[[x2-x3, -x1*(x2-x3)],[x2-x1, -x3*(x2-x1)]])   # t -> u
    a,b,c,d = M.inverse().list()                                  # t = (a u + b)/(c u + d)
    g = sum(ft[i]*(a*u+b)^i*(c*u+d)^(12-i) for i in range(13))
    g = g/g.leading_coefficient()
    assert all(cc in QQ for cc in g.list())
    Gb = R2(sum(QQ(cc)*XX^i*ZZ_^(12-i) for i,cc in enumerate(g.list())))
    Gb = Gb*lcm([cc.denominator() for cc in Gb.coefficients()]); Gb = Gb/gcd([ZZ(cc) for cc in Gb.coefficients()])
    try:
        Gr, Mr = Gb.change_ring(ZZ).reduced_form(return_conjugation=True, prec=300)
    except Exception as e:
        continue
    sc = (abs(Gr.monomial_coefficient(XX^12)), max(abs(cc) for cc in Gr.coefficients()))
    if best is None or sc<best[0]:
        best=(sc,Gr,Mr,M)
sc,Gr,Mr,M = best
# Gr(X,Z) = Gb((X,Z)*Mr^T) i.e. Gr(x) = Gb(Mr x) ; total: t = Minv(Mr u)
Mtot = M.inverse()*Mr.change_ring(K)    # t = Mtot(u_red)
a,b,c,d = Mtot.list()
gr = PolynomialRing(ZZ,'u')([Gr.monomial_coefficient(XX^i*ZZ_^(12-i)) for i in range(13)])
chk = sum(ft[i]*(a*u+b)^i*(c*u+d)^(12-i) for i in range(13))
ratio = chk.leading_coefficient()/gr.leading_coefficient()
print("N=%d"%N)
print("  t = (a u + b)/(c u + d) with [a,b;c,d] =", Mtot.list())
print("  check  (c u+d)^12 * disc_w F((a u+b)/(c u+d)) == const * g(u):", chk == ratio*gr.change_ring(K), "  const =", ratio)
print("  g(u) =", gr)
print("  disc(g) =", factor(gr.discriminant()))
lc = gr.leading_coefficient()
Zx.<X> = ZZ[]
gm = Zx(lc^11*gr(X/lc)) if lc>0 else Zx((-lc)^11*gr(-X/(-lc))*(-1))
gm = Zx(sum(gr[i]*lc^(11-i)*X^i for i in range(13)))   # monic: lc^11 g(X/lc)
print("  monic integral version G(X) = lc^11 g(X/lc), lc=%d:"%lc, gm, " monic:", gm.is_monic())
# AL actions in u
Mi = Mtot.inverse()
for k,(tn,wn) in acts.items():
    if tn.numerator().degree(w)>0 or tn.denominator().degree(w)>0: continue
    nn = tn.numerator(); dd = tn.denominator()
    m = matrix(K,[[nn.monomial_coefficient(t), nn.constant_coefficient()],[dd.monomial_coefficient(t), dd.constant_coefficient()]])
    mu = Mi*m*Mtot
    nz = [cc for cc in mu.list() if cc!=0][0]; mu = mu/nz
    print("  %s acts on u by"%k, mu.list())
save((gr, gm, Mtot), "final2_%d"%N)
