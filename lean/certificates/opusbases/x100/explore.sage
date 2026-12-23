# Provenance of the toric coordinates of X_0(100) (exploration, not a generator; nothing here is read
# by Lean).  usage (from lean/): sage certificates/opusbases/x100/explore.sage
#
# Reads ../explore-g7/data_100.sobj (echelon basis of S_2(Gamma_0(100))) and ../explore-g7/toric_100.sobj
# (eigenvectors P of the 2-torus normalizing the nine del Pezzo quadrics, from toric.sage there).
# Each toric eigen-coordinate is proportional to one of the twelve cuspidal weight-two eta quotients
# of level 100 (eta_100.log there); this fixes the seven eta quotients z_0, ..., z_6 of forms.py.
# Their exponent vectors are those of z_0 plus the hexagon weights in the basis u, v, so the nine
# binomials are identities of eta products; the remaining quadric is the curve C.
import os, itertools
from sage.modular.etaproducts import qexp_eta
ex = os.path.join(os.getcwd(), 'certificates', 'opusbases', 'explore-g7')
N = 100
divs = divisors(N)
prec = 80
Rq.<q> = PowerSeriesRing(QQ, default_prec=prec)
etas = {de: Rq(qexp_eta(ZZ[['q']], prec // de + 2)(q^de).add_bigoh(prec)) for de in divs}
def qexp(r):
    f = Rq(1)
    for de in divs:
        if r.get(de, 0): f = f * etas[de]^r[de]
    return (f * q^(sum(de*r.get(de, 0) for de in divs) // 24)).add_bigoh(prec)
# the twelve cuspidal weight-two eta quotients of level 100 (eta_100.log)
ETAS = [{10: 2, 50: 2}, {2: 1, 10: 2, 50: 1}, {2: 2, 10: 2}, {1: -1, 2: 2, 10: 2, 25: 1},
        {4: 1, 10: 2, 50: 2, 100: -1}, {2: 2, 4: -1, 10: 2, 100: 1}, {1: 1, 10: 2, 25: -1, 50: 2},
        {1: -1, 2: 3, 4: -1, 10: 2, 25: 1, 50: -1, 100: 1},
        {1: 1, 2: -1, 4: 1, 10: 2, 25: -1, 50: 3, 100: -1},
        {1: -1, 2: 2, 4: -1, 5: 2, 20: 2, 25: -1, 50: 2, 100: -1},
        {2: -1, 4: 1, 10: 6, 20: -2, 50: -1, 100: 1}, {1: 1, 2: -1, 5: -2, 10: 6, 25: 1, 50: -1}]
E = matrix(QQ, [[qexp(r)[n] for n in range(prec)] for r in ETAS])
D = load(os.path.join(ex, 'data_100.sobj'))
T = load(os.path.join(ex, 'toric_100.sobj'))
B = D['basis'].matrix_from_columns(range(prec)).change_ring(QQ)
Y = T['P'].inverse() * B                # toric eigen-coordinates as q-expansions
print("weights of the eigen-coordinates (toric.sage normalization):", T['w'])
match = []
for i in range(7):
    js = [j for j in range(12) if matrix([Y.row(i), E.row(j)]).rank() == 1]
    print("eigen-coordinate", i, "is proportional to eta quotient", [ETAS[j] for j in js])
    match.append(js[0])
# In the lattice basis e1 = (1, 0), e2 = (1/2, 5/4) of toric.sage, followed by (a, b) -> (a + b, b),
# the weights become the hexagon of DP6: centre y3, then y2, y0, y1, y4, y6, y5.
order = [3, 2, 0, 1, 4, 6, 5]
Z = [ETAS[match[i]] for i in order]
print("z_0, ..., z_6 =", Z)
wt = [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
R = PolynomialRing(QQ, ['z%d' % i for i in range(7)]); zs = R.gens()
pairs = [(a, b) for a in range(7) for b in range(a, 7)]
Zq = [qexp(r) for r in Z]
M = matrix(QQ, [[(Zq[a]*Zq[b])[n] for n in range(prec)] for a, b in pairs])
K = M.left_kernel()
I = R.ideal([sum(c*zs[a]*zs[b] for c, (a, b) in zip(v, pairs)) for v in K.basis()])
def ws(a, b): return (wt[a][0] + wt[b][0], wt[a][1] + wt[b][1])
binoms = [zs[a]*zs[b] - zs[c]*zs[d] for (a, b), (c, d) in itertools.combinations(pairs, 2) if ws(a, b) == ws(c, d)]
print("binomials z_a z_b - z_c z_d with equal weights lie in the ideal:", all(f in I for f in binoms))
C = 2*zs[0]^2 - 2*zs[0]*zs[1] - 2*zs[0]*zs[2] + 2*zs[0]*zs[3] - 2*zs[0]*zs[4] - 2*zs[0]*zs[5] + 2*zs[0]*zs[6] \
    + zs[1]*zs[2] - zs[2]*zs[3] - zs[3]*zs[4] + zs[4]*zs[5] - zs[5]*zs[6] - zs[1]*zs[6]
print("the curve quadric C lies in the ideal:", C in I, "; dimension of the quadrics:", K.dimension())
