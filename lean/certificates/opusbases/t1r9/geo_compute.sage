# Row 9 (X_Delta(31), Delta = <26>): geometric certificates.  Pure computation; see geo_emit.sage.
import os, sys
here = os.path.dirname(os.path.abspath(sys.argv[0]))
D = load(os.path.join(here, '..', 'explore-t1', 'data_r9.sobj'))
g = 6
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); x = R.gens()
mons2 = D['mons2']
Qorig = [sum(c * x[i] * x[j] for c, (i, j) in zip(row, mons2)) for row in D['quadrics'].rows()]
mons3 = (sum(x) ** 3).monomials()
# --- linear syzygies of the original six quadrics, contractions -> Q_S
def syz_space(Qs):
    cols = []
    for q in Qs:
        for i in range(g):
            p = x[i] * q
            cols.append([p.monomial_coefficient(m) for m in mons3])
    return matrix(QQ, cols).left_kernel().basis_matrix()
# skew matrix: syzygies of Q_S basis
Kr = syz_space(Qorig)
mons2p = [x[i] * x[j] for i in range(g) for j in range(i, g)]
def qv(q): return vector(QQ, [q.monomial_coefficient(m) for m in mons2p])
QV = matrix(QQ, [qv(q) for q in Qorig])
contr = [sum(r[6 * k + i] * QV[k] for k in range(6)) for r in Kr.rows() for i in range(g)]
CS = matrix(QQ, contr).row_space()
assert CS.dimension() == 5
BS = CS.basis_matrix(); BS = (BS * lcm([c.denominator() for c in BS.list()])).change_ring(ZZ)
BS = BS.row_module().saturation().basis_matrix().LLL()
QS0 = [sum(c * m for c, m in zip(row, mons2p)) for row in BS.rows()]
Ks = syz_space(QS0)
A0 = matrix(R, 5, 5, lambda r, j: sum(Ks[r][6 * j + i] * x[i] for i in range(g)))
Bv = PolynomialRing(QQ, ['b%d' % i for i in range(25)]); Bm = matrix(Bv, 5, 5, Bv.gens())
eqs = []
for i in range(g):
    Ai = matrix(QQ, 5, 5, lambda r, j: A0[r][j].monomial_coefficient(x[i]))
    eqs += (Bm * Ai + (Bm * Ai).transpose()).list()
ker = matrix(QQ, [[e.monomial_coefficient(b) for b in Bv.gens()] for e in eqs]).right_kernel().basis_matrix()
assert ker.nrows() == 1
B = matrix(QQ, 5, 5, list(ker[0])); B = B * lcm([c.denominator() for c in B.list()])
Om = B * A0   # skew 5x5 of linear forms
assert Om + Om.transpose() == 0
def pf4(M, rows):
    a, b, c, d = rows
    return M[a][b] * M[c][d] - M[a][c] * M[b][d] + M[a][d] * M[b][c]
def pfvec(M):
    return [(-1) ** j * pf4(M, [i for i in range(5) if i != j]) for j in range(5)]
QS = [-p for p in pfvec(Om)]   # Om * QS = 0, QS spans Q_S
assert all(sum(Om[r][j] * QS[j] for j in range(5)) == 0 for r in range(5))
assert matrix(QQ, [qv(q) for q in QS]).row_space() == CS
qC = Qorig[0]
assert qv(qC) not in CS
QG = [qC] + QS
assert matrix(QQ, [qv(q) for q in QG]).rank() == 6
assert matrix(QQ, [qv(q) for q in QG]).row_space() == QV.row_space()
AZ = [matrix(ZZ, 5, 5, lambda r, c: Om[r][c].monomial_coefficient(x[i])) for i in range(g)]
def hess(q): return matrix(ZZ, g, g, lambda i, j: q.derivative(x[i]).derivative(x[j]))
QZ = [hess(q) for q in QG]
save({'QZ': QZ, 'AZ': AZ, 'QG': QG, 'Om': Om}, os.path.join(here, 'geo_base.sobj'))
print("QG:"); [print("  ", q) for q in QG]
print("Om:"); print(Om)
