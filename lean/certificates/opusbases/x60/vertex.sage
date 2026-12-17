# Vertex certificate for X₀(60): with QZ_k = 2 M_k (integer symmetric matrices of the ten quadrics)
# and p ∈ ℂ⁷, the squares of p1, p3, p5, p0 - 2p6, p2 - p6, p4 + p6 are rational combinations of
# the 2x2 minors (QZ_a p)_i (QZ_b p)_j - (QZ_a p)_j (QZ_b p)_i. Prints the coefficients used in the
# `linear_combination` steps of `X60.vertex` (Paper60/OpusBases/X60/QuadC.lean). Run from lean/.
load("certificates/opusbases/x60/branch_common.sage")
Rq = PolynomialRing(QQ, ['p%d' % i for i in range(7)]); p = vector(Rq, Rq.gens())
def QZ(Q): return matrix(QQ,7,7,lambda i,j: (Q.monomial_coefficient(X[i]*X[j]) if i != j else 2*Q.monomial_coefficient(X[i]^2)) if True else 0)
QZs = []
for Q in Qs:
    M = matrix(QQ,7,7)
    for i in range(7):
        for j in range(7):
            if i == j: M[i,i] = 2*QQ(Q.monomial_coefficient(X[i]^2))
            else: M[i,j] = QQ(Q.monomial_coefficient(X[min(i,j)]*X[max(i,j)]))
    QZs.append(M)
vq = vector(QQ,[2,0,1,0,-1,0,1]); hz = vector(QQ,[1,0,1,0,-1,0,2])
print([ (M*vq) for M in QZs])
cols = [M*p for M in QZs]
minors = []
for a in range(10):
    for b in range(a+1,10):
        for i in range(7):
            for j in range(i+1,7):
                m = cols[a][i]*cols[b][j] - cols[a][j]*cols[b][i]
                if m != 0: minors.append(((a,b,i,j), m))
mons = sorted(set(mm for _,m in minors for mm in m.monomials()))
def vec(f): return vector(QQ,[f.monomial_coefficient(mm) for mm in mons])
# greedy basis
basis = []; B = matrix(QQ,0,len(mons))
for key,m in minors:
    B2 = B.stack(vec(m))
    if B2.rank() > B.rank(): B = B2; basis.append((key,m))
print("basis size", len(basis))
targets = [p[1], p[3], p[5], p[0]-2*p[6], p[2]-p[6], p[4]+p[6]]
certs = []
for t in targets:
    sol = B.solve_left(vec(t^2))
    terms = [(basis[k][0], sol[k]) for k in range(len(basis)) if sol[k] != 0]
    assert t^2 == sum(c*dict(basis)[key] if False else c*[m for kk,m in basis if kk==key][0] for key,c in terms)
    certs.append(terms)
    print(t, len(terms))
for t,terms in zip(targets, certs): print(t, terms)
