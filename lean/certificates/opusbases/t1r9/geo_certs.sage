# Row 9: linear-algebra certificates over Q (pivots, syzygies, commutant, annihilator, rank-2 locus).
import os, sys, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
B = load(os.path.join(here, 'geo_base.sobj'))
QZ = B['QZ']; AZ = B['AZ']; g = 6
out = {}
# (a) pivots for quad_complete
mons = [(i, j) for i in range(g) for j in range(i, g)]
def coef(k, m):
    i, j = m
    return QZ[k][i][j] if i != j else QZ[k][i][i] / 2   # coefficient of x_i x_j in q_k
CM = matrix(QQ, [[coef(k, m) for m in mons] for k in range(6)])
# greedy pivots with small determinant
best = None
for piv in itertools.combinations(range(21), 6):
    W = CM.matrix_from_columns(list(piv))
    d = W.det()
    if d != 0 and (best is None or abs(d) < abs(best[1])):
        best = (piv, d)
        if abs(d) == 1: break
piv, dW = best
print("pivots", [mons[p] for p in piv], "det", dW)
# use Hessian entries: QZ[k][piv]
Wh = matrix(ZZ, [[QZ[k][mons[p][0]][mons[p][1]] for p in piv] for k in range(6)])  # rows k, cols l
print("Wh det", Wh.det())
out['piv'] = [mons[p] for p in piv]
out['pairs'] = [mons[p] for p in range(21) if p not in piv]
out['Wh'] = Wh
# (b) syzygy classification certificate
rowS = lambda r, k, i: 0 if k == 0 else AZ[i][r][k - 1]
V = [(k, i) for k in range(6) for i in range(g)]
# check rows are syzygies & span: solve the syzygy space
R6 = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xx = R6.gens()
qs = [sum(QZ[k][i][j] * xx[i] * xx[j] for i in range(g) for j in range(g)) for k in range(6)]
mons3 = (sum(xx) ** 3).monomials()
cols = [[(xx[i] * qs[k]).monomial_coefficient(m) for m in mons3] for (k, i) in V]
Ksp = matrix(QQ, cols).left_kernel().basis_matrix()
assert Ksp.nrows() == 5
RS = matrix(QQ, [[rowS(r, k, i) for (k, i) in V] for r in range(5)])
assert RS.row_space() == Ksp.row_space()
# pivot coordinates for g
pivS = None
for cand in itertools.combinations(range(36), 5):
    Mc = RS.matrix_from_columns(list(cand))
    if Mc.det() != 0:
        pivS = cand; break
Mc = RS.matrix_from_columns(list(pivS))
gam = Mc.inverse()      # g(s) = s_piv * gam  (row vector): s = g * RS
# s = sum_r g_r RS_r with g = s_piv * Mc^{-1}
Dg = lcm([c.denominator() for c in gam.list()])
gamZ = (gam * Dg).change_ring(ZZ)    # gamZ[p][r]
print("pivS", [V[p] for p in pivS], "Dg", Dg)
# evaluation points
pts = []
for i in range(g):
    v = [0] * g; v[i] = 1; pts.append(v)
for i in range(g):
    for j in range(i + 1, g):
        for s in [1, -1]:
            v = [0] * g; v[i] = 1; v[j] = s; pts.append(v)
for i, j, k in itertools.combinations(range(g), 3):
    v = [0] * g; v[i] = v[j] = v[k] = 1; pts.append(v)
def qval(k, v): return sum(QZ[k][a][b] * v[a] * v[b] for a in range(g) for b in range(g))
EV = matrix(QQ, [[v[i] * qval(k, v) for (k, i) in V] for v in pts])   # npts x 36
print("eval rank", EV.rank(), "npts", len(pts))
# targets: for each coordinate (k,i): D*(delta - sum_r g_r rowS) with g_r = sum_p gam[p][r] s_p
lam = []
Dt = Dg
targets = []
for (k, i) in V:
    t = vector(QQ, [0] * 36)
    t[V.index((k, i))] += 1
    for r in range(5):
        for pi_, p in enumerate(pivS):
            t[p] -= gam[pi_][r] * rowS(r, k, i)
    targets.append(t)
lams = []
for t in targets:
    sol = EV.solve_left(t)   # sol * EV = t
    lams.append(sol)
Dl = lcm([c.denominator() for s in lams for c in s] + [Dg])
print("Dl", Dl, "max lam", max(abs(c * Dl) for s in lams for c in s))
out.update({'pivS': [V[p] for p in pivS], 'gamZ': gamZ, 'Dg': Dg, 'pts': pts, 'Dl': Dl,
            'lams': [[(m, ZZ(c * Dl)) for m, c in enumerate(s) if c != 0] for s in lams],
            'targets': [[ZZ(c * Dl) for c in t] for t in targets]})
print("lam lengths", [len(l) for l in out['lams']])
# (c) common kernel of AZ_i
E = []
for i in range(g):
    for r in range(5):
        E.append(vector(QQ, AZ[i][r]))
EM = matrix(QQ, E)
ck = []
for a in range(5):
    t = vector(QQ, [1 if b == a else 0 for b in range(5)])
    sol = EM.solve_left(t)
    d = lcm([c.denominator() for c in sol])
    ck.append((d, [(m, ZZ(c * d)) for m, c in enumerate(sol) if c != 0]))
out['ck'] = ck
print("common kernel cert", [(d, len(l)) for d, l in ck])
# (d) commutant: H AZ_i - AZ_i H^T = 0 => H = H00 I
Hv = [(a, b) for a in range(5) for b in range(5)]
rowsC = []
for i in range(g):
    A = AZ[i]
    for a in range(5):
        for b in range(5):
            # (H A)_{ab} - (A H^T)_{ab} = sum_c H_ac A_cb - sum_c A_ac H_bc
            v = vector(QQ, [0] * 25)
            for c in range(5):
                v[Hv.index((a, c))] += A[c][b]
                v[Hv.index((b, c))] -= A[a][c]
            rowsC.append(v)
CMm = matrix(QQ, rowsC)
assert CMm.right_kernel().dimension() == 1
cc = []
for (a, b) in Hv:
    t = vector(QQ, [0] * 25)
    t[Hv.index((a, b))] += 1
    if a == b: t[Hv.index((0, 0))] -= 1
    if t == 0:
        cc.append((1, [])); continue
    sol = CMm.solve_left(t)
    d = lcm([c.denominator() for c in sol])
    cc.append((d, [(m, ZZ(c * d)) for m, c in enumerate(sol) if c != 0]))
out['cc'] = cc
print("commutant cert", [(d, len(l)) for d, l in cc])
# (e) injectivity of Omega
OI = matrix(QQ, [[AZ[i][a][b] for i in range(g)] for a in range(5) for b in range(5)])  # 25 x 6
oi = []
for i in range(g):
    t = vector(QQ, [1 if j == i else 0 for j in range(g)])
    sol = OI.solve_left(t)
    d = lcm([c.denominator() for c in sol])
    oi.append((d, [(m, ZZ(c * d)) for m, c in enumerate(sol) if c != 0]))
out['oi'] = oi
print("omega inj cert", [(d, len(l)) for d, l in oi])
# (f) annihilator N
Wv = [(a, b) for a in range(5) for b in range(5)]
eqN = []
for a in range(5):
    for b in range(5):
        v = vector(QQ, [0] * 25); v[Wv.index((a, b))] += 1; v[Wv.index((b, a))] += 1
        eqN.append(v)
for i in range(g):
    eqN.append(vector(QQ, [AZ[i][a][b] for (a, b) in Wv]))
EN = matrix(QQ, eqN)
Nsp = EN.right_kernel()
assert Nsp.dimension() == 4
upp = [(a, b) for a in range(5) for b in range(a + 1, 5)]
# choose 4 pivot upper entries giving integral echelon basis
best = None
for cand in itertools.combinations(upp, 4):
    Mx = Nsp.basis_matrix().matrix_from_columns([Wv.index(p) for p in cand])
    if Mx.det() != 0:
        Nb = Mx.inverse() * Nsp.basis_matrix()   # rows: N_l with N_l[piv l'] = delta
        den = lcm([c.denominator() for c in Nb.list()])
        h = max(abs(c) for c in Nb.list())
        if best is None or (den, h) < best[0]:
            best = ((den, h), cand, Nb)
(den, h), pivN, Nb = best
print("N pivots", pivN, "den", den, "height", h)
out['pivN'] = pivN
out['NZ'] = [matrix(ZZ, 5, 5, list(r * den)) for r in Nb.rows()]
out['Nden'] = den
an = []
for (a, b) in Wv:
    t = vector(QQ, [0] * 25); t[Wv.index((a, b))] += 1
    for l, p in enumerate(pivN):
        t[Wv.index(p)] -= Nb[l][Wv.index((a, b))]
    if t == 0:
        an.append((1, [])); continue
    sol = EN.solve_left(t)
    d = lcm([c.denominator() for c in sol])
    an.append((d, [(m, ZZ(c * d)) for m, c in enumerate(sol) if c != 0]))
out['an'] = an
print("annihilator cert", [(d, len(l)) for d, l in an])
save(out, os.path.join(here, 'geo_certs.sobj'))
