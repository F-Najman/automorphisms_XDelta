# X_0(57): net of quadrics, discriminant, structure.
R.<x0,x1,x2,x3,x4> = PolynomialRing(QQ)
Q1 = -x1^2 + 12*x3^2 + x4^2
Q2 = -x0*x2 - 2*x0*x3 + x1*x4
Q3 = x0^2 + 2*x1^2 - 3*x2^2 + 4*x2*x3
Qs = [Q1, Q2, Q3]
X = R.gens()
def gram(Q):
    return matrix(QQ, 5, 5, lambda i, j: Q.derivative(X[i]).derivative(X[j]) / 2)
L.<l1,l2,l3> = PolynomialRing(QQ)
G = sum(l * gram(Q).change_ring(L) for l, Q in zip((l1,l2,l3), Qs))
D = G.det()
print("discriminant quintic D =", D.factor())
# blocks: Pi = (x0,x2,x3), Lline = (x1,x4)
GP = G.matrix_from_rows_and_columns([0,2,3],[0,2,3]); GL = G.matrix_from_rows_and_columns([1,4],[1,4])
C3 = GP.det(); C2 = GL.det()
print("C3 =", C3.factor()); print("C2 =", C2.factor())
print("off-diagonal block zero:", G.matrix_from_rows_and_columns([0,2,3],[1,4]) == 0)
# singular points of C3
J3 = L.ideal([C3.derivative(v) for v in (l1,l2,l3)])
print("Sing(C3):", J3.radical().gens(), " ; rank of GP at (1,0,0):", GP.subs({l1:1,l2:0,l3:0}).rank())
# tangent cone of C3 at (1,0,0)
print("C3 at l1=1:", C3.subs({l1:1}))
# parametrise C2: lambda = (2u^2, 4uv, u^2+v^2)
S.<u,v> = PolynomialRing(QQ)
lam = (2*u^2, 4*u*v, u^2 + v^2)
print("C2(param) =", C2(*lam))
P6 = C3(*lam)
print("sextic P(u,v) = C3(param) =", P6, " = ", P6.factor())
T.<t> = PolynomialRing(QQ)
Pt = P6(1, t); print("P(1,t) =", Pt, " factor:", Pt.factor(), " disc:", Pt.discriminant().factor())
Pt2 = P6(t, 1); print("P(t,1) =", Pt2)
G6 = Pt.galois_group(); print("Galois group order:", G6.order(), G6)
# check rank-1 statement: r_lambda = (u x4 + v x1)^2
rl = sum(l*q for l, q in zip(lam, [(-x1^2 + x4^2), x1*x4, 2*x1^2]))
print("r_lam =", R.change_ring(S)(1)*0 + rl if False else rl)
# canonical ideal check: genus 5 curve, complete intersection, smooth?
I = R.ideal(Qs)
print("dim (affine cone) =", I.dimension(), " ; degree", I.hilbert_polynomial())
# primes where P splits completely with distinct roots
good = []
for p in primes(5, 2000):
    f = Pt.change_ring(GF(p))
    if f.degree() == 6 and f.discriminant() != 0 and len(f.roots()) == 6:
        good.append(p)
print("primes < 2000 where P(1,t) splits completely:", good)
