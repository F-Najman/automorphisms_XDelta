prec = 80
R.<q> = PowerSeriesRing(QQ, default_prec=prec)
def eta(d):
    return R(prod([(1 - q^(d*n)) for n in range(1, prec//d + 2)]).add_bigoh(prec))
chi23 = lambda n: kronecker_symbol(-23, n)
W1 = q * eta(1) * eta(23); W3 = q^3 * eta(3) * eta(69)
def E(chi, h, t):
    c = [0]*prec; c[0] = h
    for n in range(1, prec):
        if n % t == 0: c[n] = 2*sum(chi(d) for d in divisors(n//t))
    return R(c, prec)
E1 = E(chi23, 3, 1); E3 = E(chi23, 3, 3)
prods = [W1^2, W1*W3, W3^2, W1*E1, W1*E3, W3*E1]
P = matrix(QQ, [[f[n] for n in range(prec)] for f in prods])
Mm = P.echelon_form()
m = [R(list(r), prec) for r in Mm.rows()]
S = CuspForms(Gamma0(69), 2)
f69a = [f for f in S.newforms('a') if f.hecke_eigenvalue_field() == QQ][0]
y0 = R([f69a[n] for n in range(prec)], prec)
xs = [y0] + m
for x in xs: print(x.add_bigoh(10))
mons = [(i,j) for i in range(7) for j in range(i,7)]
Pm = matrix(QQ, [[ (xs[i]*xs[j])[n] for n in range(prec)] for (i,j) in mons])
K = Pm.left_kernel().basis_matrix()
print("quadrics", K.nrows())
Rp = PolynomialRing(QQ, ['x%d'%i for i in range(7)])
X = Rp.gens()
Qs = [sum(r[k]*X[i]*X[j] for k,(i,j) in enumerate(mons)) for r in K.rows()]
for Q in Qs: print(Q)
