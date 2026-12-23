for N in [38,44,54,61]:
    S = CuspForms(Gamma0(N),2)
    prec = 120
    B = [f.qexp(prec) for f in S.basis()]
    R = PowerSeriesRing(QQ,'q',default_prec=prec)
    mons = [(i,j) for i in range(4) for j in range(i,4)]
    M = matrix(QQ,[[ (B[i]*B[j]).padded_list(prec)[k] for k in range(prec)] for (i,j) in mons])
    K = M.left_kernel()
    print(N, "quadrics:", K.dimension())
    for v in K.basis():
        Q = matrix(QQ,4,4)
        for c,(i,j) in zip(v,mons):
            if i==j: Q[i,i]+=c
            else: Q[i,j]+=c/2; Q[j,i]+=c/2
        print("  rank", Q.rank(), "det", Q.det().factor() if Q.det()!=0 else 0)
