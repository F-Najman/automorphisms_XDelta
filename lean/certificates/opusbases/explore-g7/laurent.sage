# The curve on the toric sextic del Pezzo (levels 80, 100) as a Laurent polynomial f(x, y) with Newton
# polygon twice the hexagon; T_C = torus elements preserving f; singular points of f = 0 on the torus
# (must be none) and the points on the boundary (the six lines).   usage: sage laurent.sage N
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
T = load(os.path.join(here, 'toric_%d.sobj' % N)); g = 7
w = [vector(QQ, v) for v in T['w']]
# lattice basis: two hexagon vertices e1, e2 with every weight an integral combination
c = w.index(vector(QQ, [0, 0]))
verts = [v for v in w if v != 0]
e1 = verts[0]; e2 = next(v for v in verts if matrix([e1, v]).det() != 0 and all((matrix([e1, v]).transpose().solve_right(u)).denominator() == 1 for u in verts))
B = matrix([e1, e2]).transpose()
lat = [tuple(B.solve_right(v)) for v in w]
print("N", N, ": lattice coordinates of the 7 weights:", lat)
Ry = PolynomialRing(QQ, ['y%d' % i for i in range(g)])
qC = Ry(T['qC'])
L.<x, y> = LaurentPolynomialRing(QQ)
f = sum(cf * x^(ZZ(lat[m.exponents()[0].index(1) if 2 not in m.exponents()[0] else m.exponents()[0].index(2)][0]) + 0) for cf, m in [] ) if False else 0
for cf, m in zip(qC.coefficients(), qC.monomials()):
    e = m.exponents()[0]
    idx = [i for i in range(g) for _ in range(e[i])]
    a = sum(vector(QQ, lat[i]) for i in idx)
    f += cf * x^ZZ(a[0]) * y^ZZ(a[1])
print("  f =", f)
supp = [vector(ZZ, list(m.exponents()[0])) for m in f.monomials()]
diffs = matrix(ZZ, [s - supp[0] for s in supp[1:]])
print("  index of the lattice spanned by differences of the support:", diffs.elementary_divisors()[:2], "-> |T_C| =", prod([d for d in diffs.elementary_divisors() if d != 0][:2]))
# singular points on the torus
P.<X, Y, Z> = QQ[]
num = (f * x^20 * y^20).polynomial(x) if False else None
F2 = (f * x^8 * y^8)
Fp = P(str(F2).replace('x', 'X').replace('y', 'Y'))
I = P.ideal([Fp, X*Fp.derivative(X), Y*Fp.derivative(Y), X*Y*Z - 1])
print("  singular points of f = 0 on the torus: ideal is (1):", I.groebner_basis() == [1])
