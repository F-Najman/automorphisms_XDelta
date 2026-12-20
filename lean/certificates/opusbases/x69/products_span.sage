prec = 150
R.<q> = PowerSeriesRing(QQ, default_prec=prec)
def eta(d):
    return R(prod([(1 - q^(d*n)) for n in range(1, prec//d + 2)]).add_bigoh(prec))
chi23 = lambda n: kronecker_symbol(-23, n)
chi3 = lambda n: kronecker_symbol(-3, n)
W1 = q * eta(1) * eta(23)
W3 = q^3 * eta(3) * eta(69)
def E(chi, h, t):
    c = [0]*prec
    c[0] = h
    for n in range(1, prec):
        if n % t == 0:
            c[n] = 2*sum(chi(d) for d in divisors(n//t))
    return R(c, prec)
E1 = E(chi23, 3, 1); E3 = E(chi23, 3, 3)
F1 = E(chi3, 1/3, 1); F23 = E(chi3, 1/3, 23)
print("F1", F1.add_bigoh(10))
prods = {'W1W1':W1^2,'W1W3':W1*W3,'W3W3':W3^2,'W1E1':W1*E1,'W1E3':W1*E3,'W3E1':W3*E1,'W3E3':W3*E3,
         'E1E1':E1^2,'E1E3':E1*E3,'E3E3':E3^2,'F1F1':F1^2,'F1F23':F1*F23,'F23F23':F23^2}
names = list(prods)
P = matrix(QQ, [[prods[k][n] for n in range(prec)] for k in names])
print("rank all products", P.rank())
M2 = ModularForms(Gamma0(69), 2)
print("dim M2", M2.dimension())
S = CuspForms(Gamma0(69), 2)
SB = matrix(QQ, [[f[n] for n in range(prec)] for f in S.q_expansion_basis(prec)])
MB = matrix(QQ, [[f[n] for n in range(prec)] for f in M2.q_expansion_basis(prec)])
print("rank products+M2", P.stack(MB).rank())
# cusp forms in the span of products
V = P.row_space(); Sv = SB.row_space()
I = V.intersection(Sv)
print("dim span cap S2", I.dimension())
nf = S.newforms('a')
for f in nf:
    print(f, f.hecke_eigenvalue_field())
# which newform missing from the 7 cusp products
C7 = matrix(QQ, [[prods[k][n] for n in range(prec)] for k in names[:7]])
print("rank 7", C7.rank())
for f in nf:
    K = f.hecke_eigenvalue_field()
    for emb in K.embeddings(QQbar) if K != QQ else [None]:
        pass
f69a = [f for f in nf if f.hecke_eigenvalue_field() == QQ][0]
v = vector(QQ, [f69a[n] for n in range(prec)])
print("69a in span of 7 cusp products?", v in C7.row_space())
print("69a", [f69a[n] for n in range(20)])
# combination of E-products expressing 69a?
print("69a in span of all products?", v in V)
