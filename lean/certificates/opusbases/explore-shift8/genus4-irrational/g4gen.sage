import itertools
def analyze(N, prec=300):
    S = CuspForms(Gamma0(N),2)
    B = [f.qexp(prec) for f in S.basis()]
    mons = [(i,j) for i in range(4) for j in range(i,4)]
    M = matrix(QQ,[[ (B[i]*B[j]).padded_list(prec)[k] for k in range(prec)] for (i,j) in mons])
    v = M.left_kernel().basis()[0]
    Q = matrix(QQ,4,4)
    for c,(i,j) in zip(v,mons):
        if i==j: Q[i,i]+=c
        else: Q[i,j]+=c/2; Q[j,i]+=c/2
    d = Q.det()
    K = QuadraticField(d.squarefree_part(), 'a') if not d.is_square() else QQ
    print(N, "det", d, "field", K)
    # find isotropic splitting over K: Q equivalent to x0x3 - x1x2
    R = PolynomialRing(K, 'x', 4); X = R.gens()
    q = sum(Q[i,j]*X[i]*X[j] for i in range(4) for j in range(4))
    # find a 2-dim isotropic subspace: use Sage's quadratic form tools over K
    QK = QuadraticForm(K, 2*Q.change_ring(K))
    return Q, K
for N in [38, 44]:
    analyze(N)
