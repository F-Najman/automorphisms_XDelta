N=54; prec=200
S = CuspForms(Gamma0(N),2)
B = [f.qexp(prec) for f in S.basis()]
for f in B: print(f.padded_list(14))
mons = [(i,j) for i in range(4) for j in range(i,4)]
M = matrix(QQ,[[ (B[i]*B[j]).padded_list(prec)[k] for k in range(prec)] for (i,j) in mons])
v = M.left_kernel().basis()[0]
Q = matrix(QQ,4,4)
for c,(i,j) in zip(v,mons):
    if i==j: Q[i,i]+=c
    else: Q[i,j]+=c/2; Q[j,i]+=c/2
print(Q)
R.<x0,x1,x2,x3> = QQ[]
X = vector([x0,x1,x2,x3])
q = X*Q*X
print("quadric", q)
