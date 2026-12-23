# Final per-level computation in "nice" split coordinates.
import sys, itertools
N = int(sys.argv[1])
Q, C, qs = load("can_%d"%N)
ops = load("ops_%d"%N)
R = Q.parent(); X0,X1,X2,X3 = R.gens()
Dsq = {38:-3, 44:-2, 61:-1}[N]
K.<s> = QuadraticField(Dsq)
RK = R.change_ring(K); x0,x1,x2,x3 = RK.gens()
sig = K.automorphisms()[1]
if N==38:
    om = (s-1)/2   # primitive cube root of unity
    Ys = [x0-2*x1-2*x3, om*(x1-x2)-x3, -sig(om)*(x1-x2)+x3, -x2]; cQ = 1
elif N==44:
    Ys = [x0-2*x1+3*x2-2*x3, (1+s)*x1+(1-2*s)*x2-3*x3, (s-1)*x1-(1+2*s)*x2+3*x3, -3*x2]; cQ = 3
else:
    Ys = [x0-x1-x2, s*x1-x2+x3, s*x1+x2-x3, -x2-x3]; cQ = 1
print("N =",N," K = Q(sqrt(%d)), s = sqrt(%d)"%(Dsq,Dsq))
for i,y in enumerate(Ys): print("  Y%d ="%i, y)
print("  Y0*Y3 - Y1*Y2 == %d*Q :"%cQ, Ys[0]*Ys[3]-Ys[1]*Ys[2] == cQ*RK(Q))
print("  Y2 == -conj(Y1):", Ys[2] == -Ys[1].map_coefficients(sig))
Y = matrix(K,[[y.monomial_coefficient(v) for v in RK.gens()] for y in Ys])
Rtw.<t,w> = K[]
Xp = Y.inverse()*vector(Rtw,[1,t,w,t*w])
assert Q(*Xp)==0
F = C(*Xp)
# normalize: make coefficients small: divide by a coefficient
cf = F.coefficients()
F = F / F.monomial_coefficient(t^3*w^3) if F.monomial_coefficient(t^3*w^3)!=0 else F/cf[0]
den = lcm([c.denominator() for c in F.coefficients()]); F = F*den
g_ = gcd([c for c in F.coefficients()]) if False else 1
print("F(t,w) =", F)
print("  bidegree", F.degree(t), F.degree(w))
Kx.<x> = K[]
ft = Kx(F.discriminant(w).univariate_polynomial().list())
fw = Kx(F.discriminant(t).univariate_polynomial().list())
for name,f in [("disc_w F (branch pts of t-map)",ft),("disc_t F (branch pts of w-map)",fw)]:
    print(name,": deg",f.degree()," squarefree",f.is_squarefree(), " irreducible over K", f.is_irreducible())
    print("   =", f.leading_coefficient(), "*", f.monic())
ftb = ft.map_coefficients(sig)
print("  B_w = -conj(B_t):", (fw.monic() - (ftb(-x)).monic())==0)
print("  coefficient of t^3 in F (as cubic in t):", F.coefficient({t:3}), " ; of w^3:", F.coefficient({w:3}))
# AL actions
def mob(A):
    M = Y*A.change_ring(K)*Y.inverse()
    Mp = M*vector(Rtw,[1,t,w,t*w])
    Fr = Rtw.fraction_field()
    return Fr(Mp[1])/Fr(Mp[0]), Fr(Mp[2])/Fr(Mp[0])
acts = {}
for k,A in ops.items():
    tn,wn = mob(A)
    print("  %s: t -> %s ,  w -> %s"%(k,tn,wn))
    acts[k]=(tn,wn)
# descent via the swap
swap = {38:"w19",44:"w44",61:"w61"}[N]
tn,_ = acts[swap]
hn = tn.numerator(); hd = tn.denominator()
H = matrix(K,[[hn.monomial_coefficient(w), hn.constant_coefficient()],[hd.monomial_coefficient(w), hd.constant_coefficient()]])*matrix(K,[[-1,0],[0,1]])
# semilinear involution s(x) = H(conj x) on P1_t preserving B_t  (since t(conj pt) = -conj(w(pt)))
print("  semilinear involution on P1_t from %s o conj: x -> H(conj x), H ="%swap, H.list())
A_,B_,C_,D_ = H.list()
Rpq.<p,q> = QQ[]
RpqK = Rpq.change_ring(K)
Xv = RpqK(p)+s*RpqK(q); Xb = RpqK(p)-s*RpqK(q)
eq = C_*Xv*Xb + D_*Xv - A_*Xb - B_
g0 = Rpq(eq.map_coefficients(lambda z: z[0])); g1 = Rpq(eq.map_coefficients(lambda z: z[1]))
gg = g0 if g0!=0 else g1
Cn = Conic(QQ, gg.homogenize('z'))
print("  fixed-point conic:", gg, "=0 ; rational point:", Cn.has_rational_point())
save((F,ft,fw,Y,H,acts), "final_%d"%N)
