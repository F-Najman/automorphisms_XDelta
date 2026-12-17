# Step 1: canonical model of X0(N) from Sage basis: quadric, cubic
import sys
N = int(sys.argv[1])
PREC = 120
S = CuspForms(Gamma0(N),2)
B = S.basis()
g = len(B)
assert g == 4
R.<X0,X1,X2,X3> = QQ[]
Xs = [X0,X1,X2,X3]
qs = [f.qexp(PREC) for f in B]
print("basis:")
for f in qs: print("  ", f.add_bigoh(16))
def rels(deg):
    mons = [m for m in (sum(Xs)^deg).monomials()]
    rows = []
    for m in mons:
        e = m.exponents()[0]
        s = prod(qs[i]^e[i] for i in range(4))
        rows.append([s[n] for n in range(PREC)])
    M = matrix(QQ, rows)
    K = M.kernel()
    return [sum(c*m for c,m in zip(v,mons)) for v in K.basis()]
Q2 = rels(2)
print("quadrics:", Q2)
Q = Q2[0]
H = matrix(QQ,4,4,lambda i,j: Q.derivative(Xs[i]).derivative(Xs[j]))
print("Hessian det:", H.det(), " det(Gram=H/2):", (H/2).det(), " rank:", H.rank())
C3 = rels(3)
print("cubic relations dim:", len(C3))
# find a cubic not in Q*linear
V = []
mons3 = (sum(Xs)^3).monomials()
def vec(p): return vector(QQ,[p.monomial_coefficient(m) for m in mons3])
QL = matrix(QQ,[vec(Q*x) for x in Xs])
for c in C3:
    if vec(c) not in QL.row_space():
        print("cubic:", c)
        break
save((Q, c, [str(f) for f in qs]), "can_%d"%N)
