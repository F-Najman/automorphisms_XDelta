# Table 1, row 12 (X_Δ(36), Δ = {1, 17, 19, 35}): derivation of the toric coordinates used by
# forms.py. Not needed to reproduce the Lean data (forms.py hard-codes CNUM and checks everything);
# this records where CNUM comes from.
#
# Run from lean/ with `sage certificates/opusbases/t1r12/explore.sage`.
#
# 1. The integral echelon basis x of S₂(Γ_Δ(36)) and the ten LLL-reduced quadrics, exactly as in
#    certificates/opusbases/explore-t1/setup.sage (key r12).
# 2. Q_S, the quadrics of the sextic del Pezzo surface: the span of the quadrics singular at
#    points of the curve. It was computed with Magma (explore-t1/dp6.m, reconstruction over ℚ from
#    p = 999999937); EQ below is its echelon basis in terms of the ten quadrics.
# 3. The Lie algebra L(Q_S) (dimension 3, abelian); its eigenvectors over ℚ(ω) are the toric
#    coordinates. Each is character-pure (checked against CuspForms(χ, 2) for the three characters
#    trivial on Δ), normalized to start with q, and ordered by the weights of DP6.
# 4. Their expressions in the seven Eisenstein products of forms.py give CNUM; the nine binomials
#    hold with coefficient one and the curve quadric is the edge form
#    z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁.
import re
from math import gcd

N = 36
G = GammaH(N, [17, 19, 35])
g = G.genus()
assert g == 7 and G.index() == 216
prec = 120
K.<w> = CyclotomicField(3)

# ---------------------------------------------------------------- 1. basis and quadrics
S = CuspForms(G, 2)
B = S.q_expansion_basis(prec)
M = matrix(QQ, [[f[n] for n in range(prec)] for f in B])
M = M * lcm([c.denominator() for c in M.list()])
M = M.change_ring(ZZ).row_module().saturation().basis_matrix().echelon_form()
mons2 = [(i, j) for i in range(g) for j in range(i, g)]
sturm4 = ceil(4 * G.index() / 12)
Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
xs = [Rq(list(r), prec) for r in M.rows()]
prods = [xs[i] * xs[j] for (i, j) in mons2]
P2 = matrix(QQ, [[p[n] for n in range(sturm4 + 2)] for p in prods])
K2 = P2.left_kernel().basis_matrix()
K2 = (K2 * lcm([c.denominator() for c in K2.list()] + [1])).change_ring(ZZ)
K2 = K2.row_module().saturation().basis_matrix().LLL()
assert K2.nrows() == 10
PX = PolynomialRing(QQ, ['x%d' % i for i in range(g)])
X = PX.gens()
Quads = [sum(c * X[i] * X[j] for c, (i, j) in zip(row, mons2)) for row in K2.rows()]

# ---------------------------------------------------------------- 2. Q_S (from Magma)
EQ = [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
QS = [sum(e[i] * Quads[i] for i in range(10)) for e in EQ]


def symm(f):
    return matrix(QQ, g, g, lambda i, j: (2 if i == j else 1) * f.monomial_coefficient(X[min(i, j)] * X[max(i, j)]))


HS = [symm(f) for f in QS]

# ---------------------------------------------------------------- 3. Lie algebra, toric coordinates
idx = [(i, j) for i in range(g) for j in range(i, g)]
vec = lambda H: vector(QQ, [H[i, j] for (i, j) in idx])
Ann = matrix(QQ, [vec(H) for H in HS]).right_kernel().basis_matrix()
rows = []
for a in range(g):
    for b in range(g):
        E = matrix(QQ, g, g, {(a, b): 1})
        rows.append(sum([list(Ann * vec(E.transpose() * H + H * E)) for H in HS], []))
Lie = matrix(QQ, rows).left_kernel()
assert Lie.dimension() == 3
Ds = [matrix(QQ, g, g, list(v)) for v in Lie.basis()]
assert all(D1 * D2 == D2 * D1 for D1 in Ds for D2 in Ds)
Dg = sum((i + 2) * D for i, D in enumerate(Ds)).change_ring(K)
evs = [e for e, m in Dg.charpoly().roots()]
assert len(evs) == 7
s3 = 2 * w + 1
# DP6 order: (0,0), (1,0), (1,1), (0,1), (−1,0), (−1,−1), (0,−1)
target = [0, 5 * s3 / 4, s3 / 4, -s3, -5 * s3 / 4, -s3 / 4, s3]
RK.<qq> = PowerSeriesRing(K, default_prec=prec)
xsK = [RK([K(c) for c in x.padded_list(prec)], prec) for x in xs]
zs = []
for t in target:
    v = (Dg - t).left_kernel().basis()[0]
    f = sum(v[i] * xsK[i] for i in range(g))
    zs.append(f / f[1])
assert all(c.is_integral() for f in zs for c in f.list())

# character purity
D = DirichletGroup(N, K)
chars = [c for c in D if all(c(h) == 1 for h in [17, 19, 35])]
assert len(chars) == 3
spaces = {c: CuspForms(c, 2, base_ring=K).q_expansion_basis(prec) for c in chars}
for i, f in enumerate(zs):
    pure = []
    for c, Bc in spaces.items():
        A = matrix(K, [[K(b[n]) for n in range(prec)] for b in Bc])
        try:
            A.solve_left(vector(K, [f[n] for n in range(prec)]))
            pure.append((c.order(), c(29)))
        except ValueError:
            pass
    assert len(pure) == 1
    print("z%d character-pure:" % i, pure[0])

# binomials (coefficient one) and the curve quadric
BINOM = [((1, 4), (0, 0)), ((2, 5), (0, 0)), ((3, 6), (0, 0)), ((1, 3), (0, 2)), ((2, 4), (0, 3)),
         ((3, 5), (0, 4)), ((4, 6), (0, 5)), ((1, 5), (0, 6)), ((2, 6), (0, 1))]
for (a, b), (c, d) in BINOM:
    assert (zs[a] * zs[b] - zs[c] * zs[d]).add_bigoh(prec - 2) == 0
edges = [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)]
Med = matrix(K, [[(zs[a] * zs[b])[n] for n in range(prec)] for (a, b) in edges])
ker = Med.left_kernel()
assert ker.dimension() == 1
cv = ker.basis()[0]
cv = cv / cv[0]
assert list(cv) == [1, w, w, 1, w ** 2, w ** 2]
print("curve quadric edge coefficients:", list(cv))

# ---------------------------------------------------------------- 4. CNUM
DL9 = {1: 0, 2: 1, 4: 2, 8: 3, 7: 4, 5: 5}
EXP = {'one': (1, lambda r: 0), 'm3': (3, lambda r: 3 if r % 3 == 2 else 0),
       'm4': (4, lambda r: 3 if r % 4 == 3 else 0),
       'c12': (12, lambda r: 3 if r % 12 in (5, 7) else 0),
       'psi': (9, lambda r: 2 * DL9.get(r % 9, 0) % 6), 'psib': (9, lambda r: 4 * DL9.get(r % 9, 0) % 6)}
EXP['a36'] = (36, lambda r: (EXP['m4'][1](r) + EXP['psi'][1](r)) % 6)
EXP['b36'] = (36, lambda r: (EXP['m4'][1](r) + EXP['psib'][1](r)) % 6)


def chv(name, n):
    m, e = EXP[name]
    return K(0) if gcd(n, m) != 1 else (1 + w) ** e(n % m)


SER = [('one', 'a36', 72), ('one', 'b36', 72), ('m3', 'c12', 1), ('m4', 'psi', 1), ('m4', 'psib', 1)]


def tabE(k, n):
    al, be, sc = SER[k]
    if n == 0:
        return -sum(a * chv(be, a) for a in range(EXP[be][0])) if EXP[al][0] == 1 else K(0)
    return sc * sum(chv(al, n // d) * chv(be, d) for d in divisors(n))


Es = [RK([tabE(k, n) for n in range(prec)], prec) for k in range(5)]
PA, PB = [0, 0, 1, 2, 1, 0, 2], [4, 2, 4, 3, 2, 3, 4]
Ps = [Es[a] * Es[b] for a, b in zip(PA, PB)]
V = matrix(K, [P.padded_list(prec) for P in Ps])
for i, f in enumerate(zs):
    sol = V.solve_left(vector(K, f.padded_list(prec)))
    print("CNUM[%d] =" % i, {k: tuple(ZZ(c) for c in (72 * x).list()) for k, x in enumerate(sol) if x != 0})
