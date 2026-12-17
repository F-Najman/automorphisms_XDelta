# descent: semilinear involutions s = (swap Mobius) o (kappa * conj) on P1_t, fixed point conics
import sys
load("lib.sage")
N = int(sys.argv[1])
D = setup(N)
F = D['F']; t=D['t']; w=D['w']; K=D['K']; Y=D['Y']; sK = K.gen()
sig = K.automorphisms()[1]
# kappa: y2 = kappa * conj(y1)
y1 = Y[1]; y2 = Y[2]
y1b = vector(K,[sig(c) for c in y1])
kap = [y2[i]/y1b[i] for i in range(4) if y1b[i]!=0]
assert len(set(kap))==1; kap = kap[0]
print("kappa =", kap)
Kx.<x> = K[]
ft = Kx(F.discriminant(w).univariate_polynomial().list())
fw = Kx(F.discriminant(t).univariate_polynomial().list())
# check B_w = kappa*conj(B_t):  fw(x) ∝ conj(ft)(x/kappa)
ftb = ft.map_coefficients(sig)
chk = fw * ftb(x/kap).leading_coefficient() - ftb(x/kap)*fw.leading_coefficient()
print("B_w = kappa*conj(B_t):", chk==0)
for k,A in D['ops'].items():
    tn,wn = mobius_of(D,A)
    if tn.numerator().degree(t)==0 and tn.denominator().degree(t)==0:
        # swapping: t' = h(w);   s(x) = h(kappa*conj(x))
        hn = tn.numerator(); hd = tn.denominator()
        a = hn.monomial_coefficient(w); b = hn.constant_coefficient(); c = hd.monomial_coefficient(w); d = hd.constant_coefficient()
        H = matrix(K,[[a,b],[c,d]])*matrix(K,[[kap,0],[0,1]])  # s(x) = H(conj x)
        # involution check: H * conj(H) scalar
        HH = H*H.apply_map(sig)
        print(k, "swaps; s(x) = H(conj x), H =", H.list(), "  H*conj(H) scalar:", HH[0,1]==0 and HH[1,0]==0 and HH[0,0]==HH[1,1])
        # fixed points: x = (A xb + B)/(C xb + D) -> C x xb + D x - A xb - B = 0, x = p + q*sK
        A_,B_,C_,D_ = H.list()
        Rpq.<p,q> = QQ[]
        RpqK = Rpq.change_ring(K)
        X_ = RpqK(p) + sK*RpqK(q); Xb = RpqK(p) - sK*RpqK(q)
        eq = C_*X_*Xb + D_*X_ - A_*Xb - B_
        # components in basis 1, sK
        comps = [Rpq(eq.map_coefficients(lambda z: z[i])) for i in range(2)]
        print("   fixed-point equations:", comps)
        # each should be a multiple of one conic
        nz = [c for c in comps if c!=0]
        g0 = nz[0]
        print("   proportional:", all((c*g0.lc() - g0*c.lc())==0 for c in nz))
        Cn = Conic(QQ, g0.homogenize('z'))
        print("   conic:", Cn, " has rational point:", Cn.has_rational_point())
        if Cn.has_rational_point():
            pt = Cn.rational_point()
            print("   rational point:", pt, " => x0 =", pt[0]/pt[2] + sK*pt[1]/pt[2] if pt[2]!=0 else "at infinity")
