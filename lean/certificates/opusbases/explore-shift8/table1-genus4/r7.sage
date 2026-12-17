# row 7: N=28, Delta=<19>; cone
P.<x0,x1,x2,x3> = QQ[]
Q = x0^2 + 2*x0*x1 + x1^2 - x2^2 - 2*x2*x3 + 3*x3^2
C = x0^3 - 3*x1^3 - x0*x2^2 + 2*x1*x2*x3 + 2*x0*x3^2 - x1*x3^2
print("rank Q", QuadraticForm(QQ, Q).matrix().rank() if False else matrix(QQ,4,4,lambda i,j: Q.derivative(P.gen(i)).derivative(P.gen(j))).rank())
# coords: y0=x0+x1, y1=x2+x3, y2=2*x3, z=x0  => x1=y0-z, x3=y2/2, x2=y1-y2/2
R.<z,m,n> = QQ[]
# conic y0^2 - y1^2 + y2^2 = 0: y1^2 - y0^2 = y2^2 ; y1-y0=m^2, y1+y0=n^2, y2=m*n
y0 = (n^2-m^2)/2; y1 = (n^2+m^2)/2; y2 = m*n
sub = {x0: z, x1: y0 - z, x2: y1 - y2/2, x3: y2/2}
F = C.subs(sub)
print("Q check", Q.subs(sub))
print("F =", F)
Fz = F.polynomial(z)
print("coeffs in z:", [c.factor() if c!=0 else 0 for c in Fz.list()])
a3 = Fz[3]; a2 = Fz[2]; a1 = Fz[1]; a0 = Fz[0]
# depressed: z = w - a2/(3 a3)
S.<w> = R.fraction_field()[]
G = Fz.change_ring(R.fraction_field())(w - a2/(3*a3))
print("depressed:", [R(c*1) if c in R else c for c in G.list()])
p1 = G[1]; p0 = G[0]
print("P coefficient factored:", p1.factor() if p1!=0 else 0)
print("R coefficient factored:", p0.factor())
disc = Fz.discriminant()
print("disc:", disc.factor())
