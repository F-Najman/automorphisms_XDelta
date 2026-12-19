# Provenance of the toric coordinates of X_0(80) (exploration, not a generator; nothing here is read
# by Lean).  usage (from lean/): sage certificates/opusbases/x80/explore.sage
#
# Reads ../explore-g7/data_80.sobj (echelon basis of S_2(Gamma_0(80))) and ../explore-g7/toric_80.sobj
# (eigenvectors P of the 2-torus normalizing the nine del Pezzo quadrics, from toric.sage there).
# Each toric eigen-coordinate is, up to a constant, an eta quotient of level 80: this fixes the seven
# eta quotients z_0, ..., z_6 of forms.py. Their exponent vectors are those of z_0 = eta_4^2 eta_20^2
# plus the hexagon weights in the basis u, v, so the nine binomials are identities of eta products;
# the remaining quadric is the diagonal curve quadric C. Also prints the Ligozat orders of the z_i at
# the cusps: the coordinates of minimal order at a cusp give the edge of the hexagon containing its
# image (the boundary of the surface meets the curve exactly in the twelve cusps).
import os, itertools
from sage.modular.etaproducts import qexp_eta
ex = os.path.join(os.getcwd(), 'certificates', 'opusbases', 'explore-g7')
N = 80
divs = divisors(N)
prec = 78
Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
etas = {de: Rq(qexp_eta(ZZ[['q']], prec // de + 2)(q^de).add_bigoh(prec)) for de in divs}
def qexp(r):
    f = Rq(1)
    for de in divs:
        if r.get(de, 0): f = f * etas[de]^r[de]
    return (f * q^(sum(de*r.get(de, 0) for de in divs) // 24)).add_bigoh(prec)
# z_0, ..., z_6 (forms.py), in the order centre, (1,0), (1,1), (0,1), (-1,0), (-1,-1), (0,-1)
Z = [{4: 2, 20: 2},
     {2: -1, 4: 2, 8: 1, 10: 1, 20: 2, 40: -1},
     {2: -2, 4: 5, 8: -1, 10: 2, 20: -1, 40: 1},
     {2: -1, 4: 5, 8: -2, 10: 1, 20: -1, 40: 2},
     {2: 1, 4: 2, 8: -1, 10: -1, 20: 2, 40: 1},
     {2: 2, 4: -1, 8: 1, 10: -2, 20: 5, 40: -1},
     {2: 1, 4: -1, 8: 2, 10: -1, 20: 5, 40: -2}]
wt = [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
D = load(os.path.join(ex, 'data_80.sobj'))
T = load(os.path.join(ex, 'toric_80.sobj'))
B = D['basis'].matrix_from_columns(range(prec)).change_ring(QQ)
Y = T['P'].inverse() * B                # toric eigen-coordinates as q-expansions
print("weights of the eigen-coordinates (toric.sage normalization):", T['w'])
E = matrix(QQ, [[qexp(r)[n] for n in range(prec)] for r in Z])
# toric.sage weight of y_i is a*(1,1) + b*(-1,1) for the DP6 weight (a, b) of the matching z_j
order = []
for i in range(7):
    js = [j for j in range(7) if matrix([Y.row(i), E.row(j)]).rank() == 1]
    assert len(js) == 1
    a, b = wt[js[0]]
    assert tuple(T['w'][i]) == (a - b, a + b)
    order.append(js[0])
    print("eigen-coordinate y%d (weight %s) is proportional to z_%d =" % (i, T['w'][i], js[0]), Z[js[0]])
# the exponent vectors are affine in the weights
u = {d: Z[1].get(d, 0) - Z[0].get(d, 0) for d in divs}
v = {d: Z[3].get(d, 0) - Z[0].get(d, 0) for d in divs}
assert all(Z[i].get(d, 0) == Z[0].get(d, 0) + a*u[d] + b*v[d] for i, (a, b) in enumerate(wt) for d in divs)
R = PolynomialRing(QQ, ['z%d' % i for i in range(7)]); zs = R.gens()
pairs = [(a, b) for a in range(7) for b in range(a, 7)]
Zq = [qexp(r) for r in Z]
M = matrix(QQ, [[(Zq[a]*Zq[b])[n] for n in range(prec)] for a, b in pairs])
K = M.left_kernel()
I = R.ideal([sum(c*zs[a]*zs[b] for c, (a, b) in zip(v, pairs)) for v in K.basis()])
def ws(a, b): return (wt[a][0] + wt[b][0], wt[a][1] + wt[b][1])
binoms = [zs[a]*zs[b] - zs[c]*zs[d] for (a, b), (c, d) in itertools.combinations(pairs, 2) if ws(a, b) == ws(c, d)]
print("binomials z_a z_b - z_c z_d with equal weights lie in the ideal:", all(f in I for f in binoms))
C = zs[2]^2 + 2*zs[0]^2 - zs[1]^2 + zs[3]^2 - zs[4]^2 + zs[5]^2 + zs[6]^2
print("the curve quadric C lies in the ideal:", C in I, "; dimension of the quadrics:", K.dimension())
# Ligozat orders at the cusps 1/c
def order_at(r, c):
    return QQ(N) / 24 * sum(gcd(c, d)^2 * r.get(d, 0) / (gcd(c, N // c) * c * d) for d in divs)
for c in divs:
    o = [order_at(r, c) for r in Z]
    m = min(o)
    print("cusps 1/%d (%d of them): orders %s, minimal at z_i, i in %s" % (c, euler_phi(gcd(c, N // c)), o, [i for i in range(7) if o[i] == m]))
