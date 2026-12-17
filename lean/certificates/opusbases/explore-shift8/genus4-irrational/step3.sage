import sys
N = int(sys.argv[1])
Dsq = {38:-3, 44:-2, 61:-1}[N]
Q, C, qs = load("can_%d"%N)
ops = load("ops_%d"%N)
R = Q.parent(); Xs = R.gens()
G = matrix(QQ,4,4,lambda i,j: Q.derivative(Xs[i]).derivative(Xs[j]))/2
Bf = lambda x,y: x*G*y
P = vector(QQ,[1,0,0,0])
Pp = ops["w%d"%N]*P
W = matrix(QQ,[G*P, G*Pp]).right_kernel().basis_matrix()
Mb = matrix(QQ,[P,Pp,W[0],W[1]]).transpose()
L = Mb.inverse()
Ru.<U,V> = QQ[]
binf = Q(*list(Mb*vector([0,0,U,V])))
print("binary part:", binf)
K.<s> = QuadraticField(Dsq)
RuK = Ru.change_ring(K)
fac = RuK(binf).factor()
print("binary factored over K:", fac, "unit", fac.unit())
# Q(X) = 2B(P,P') al*be + binf(u,v)
lf = [vector(K,L[i]) for i in range(4)]  # al,be,u,v as vectors (coeffs in X)
l1, l2 = [f[0] for f in fac]
c0 = fac.unit()
assert all(f[1]==1 for f in fac)
def lin(poly):  # linear form in U,V -> vector in X
    return poly.monomial_coefficient(RuK(U))*lf[2] + poly.monomial_coefficient(RuK(V))*lf[3]
y0 = 2*Bf(P,Pp)*lf[0]; y3 = lf[1]; y1 = -c0*lin(l1); y2 = lin(l2)
Y = matrix(K,[y0,y1,y2,y3])
RK = PolynomialRing(K,'X0,X1,X2,X3'); XK = RK.gens()
yy = [sum(Y[i,j]*XK[j] for j in range(4)) for i in range(4)]
print("check y0*y3-y1*y2 == Q:", yy[0]*yy[3]-yy[1]*yy[2] == RK(Q))
for i in range(4): print("  y%d ="%i, yy[i])
save((Y,), "split0_%d"%N)
