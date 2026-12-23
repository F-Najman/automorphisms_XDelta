# Row 9: K-data, part 3: forms omega_k, lines y_ij, points s, normalizations, invariant.
import os, sys, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
B = load(os.path.join(here, 'geo_base.sobj')); C = load(os.path.join(here, 'geo_certs.sobj'))
QZ = B['QZ']; AZ = B['AZ']; NZ = C['NZ']; g = 6
P.<X> = QQ[]
f = X^5 + X^4 - 12*X^3 - 21*X^2 + X + 5
K.<e> = NumberField(f)
D5 = load(os.path.join(here, 'geo_k5.sobj'))
pts = [[K(z) for z in p] for p in D5['pts']]
ptZ = [[25 * z for z in p] for p in pts]
def integral(z): return all(c.denominator() == 1 for c in K(z).list())
assert all(integral(z) for p in ptZ for z in p)
om = [sum(p[l] * NZ[l].change_ring(K) for l in range(4)) for p in ptZ]
for w in om: assert w.rank() == 2 and w + w.transpose() == 0
def Om(x): return sum(x[i] * AZ[i].change_ring(K) for i in range(g))
pairs = [(a, b) for a in range(5) for b in range(a + 1, 5)]
def wedge(u, v): return matrix(K, 5, 5, lambda a, b: u[a] * v[b] - u[b] * v[a])
def kerline(i, j):
    M = om[i].stack(om[j])
    k = M.right_kernel().basis_matrix()
    assert k.nrows() == 1
    v = k[0]
    d = lcm([den for z in v for den in [lcm([c.denominator() for c in z.list()])]])
    v = v * d
    # remove common integer content
    cont = gcd([c for z in v for c in z.list()])
    return v / cont
y = {}
for (i, j) in pairs: y[(i, j)] = kerline(i, j)
# s-points and J to find the 5-cycle
OmM = matrix(QQ, [[AZ[i][a][b] for (a, b) in pairs] for i in range(g)])
def solve_s(W):
    w = vector(K, [W[a][b] for (a, b) in pairs])
    return OmM.change_ring(K).solve_left(w)
def comp(i, j, m): return sorted(set(range(5)) - {i, j, m})
qC = lambda v: v * QZ[0].change_ring(K) * v   # Hessian form = 2 q_C
def yy(i, j): return y[(min(i, j), max(i, j))]
def line_data(i, j):
    ms = [m for m in range(5) if m not in (i, j)]
    ss = []
    for m in ms:
        k, l = comp(i, j, m)
        ss.append(solve_s(wedge(yy(i, j), yy(k, l))))
    Mm = matrix(K, ss)
    assert Mm.rank() == 2
    c = Mm.left_kernel().basis_matrix()[0]
    n = [c[a] * ss[a] for a in range(3)]
    v = [qC(nn) for nn in n]
    E1 = sum(v); P2 = sum(z^2 for z in v)
    return P2 / E1^2
ratio = {(i, j): line_data(i, j) for (i, j) in pairs}
print(ratio)
edges = [p for p in pairs if ratio[p] == 19/49]
assert len(edges) == 5
# relabel along the cycle
adj = {a: [b for b in range(5) if (min(a, b), max(a, b)) in edges] for a in range(5)}
order = [0, adj[0][0]]
while len(order) < 5:
    nxt = [b for b in adj[order[-1]] if b != order[-2]][0]
    order.append(nxt)
print("cycle order", order)
save({'order': order, 'ptZ': [ptZ[i] for i in order]}, os.path.join(here, 'geo_order.sobj'))
