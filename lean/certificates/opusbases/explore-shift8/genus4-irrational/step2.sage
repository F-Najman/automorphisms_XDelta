import sys
N = int(sys.argv[1])
Q, C, qs = load("can_%d"%N)
R = Q.parent(); Xs = R.gens()
S = CuspForms(Gamma0(N),2)
B = S.basis()
PREC=1500
qq = [f.qexp(PREC) for f in B]
CC = ComplexField(400)
coef = [[CC(f[n]) for n in range(PREC)] for f in qq]
def ev(i, tau):
    q = exp(2*CC.pi()*CC.0*tau)
    s = CC(0); qn = CC(1)
    for n in range(PREC):
        s += coef[i][n]*qn; qn *= q
    return s
def coords(f):
    v = []; g = f
    for i in range(4):
        c = g[i+1]; v.append(c); g = g - c*qq[i]
    assert all(g[n]==0 for n in range(PREC)), "not in span"
    return vector(QQ,v)
def ideal_ok(A):
    sub = [sum(A[i,j]*Xs[j] for j in range(4)) for i in range(4)]
    I = R.ideal([Q,C])
    return (Q(sub) in I) and (C(sub) in I)
def ALmatrix(d):
    # find x,y,z,w with d*x*w - (N/d)*y*z = 1, z=1
    e = N//d
    # d*x*w - e*y = 1 : take x=1, solve d*w ≡ 1 mod e
    x = 1; z = 1
    w = Integer(inverse_mod(d, e)) if e>1 else 1
    y = (d*x*w - 1)//e if e>1 else d*w-1
    W = matrix(ZZ,[[d*x, y],[N*z, d*w]])
    assert W.det()==d
    a,b,c,dd = W.list()
    base = CC(-dd)/c + CC.0*sqrt(CC(d))/c
    pts = [base + CC(k)/(7*c) for k in range(-3,4)]
    Fm = []; Gm = []
    for tau in pts:
        assert tau.imag() > 0.02
        wt = (a*tau+b)/(c*tau+dd)
        Fm.append([ev(i,tau) for i in range(4)])
        Gm.append([CC(d)*(c*tau+dd)^(-2)*ev(i,wt) for i in range(4)])
    Fm = matrix(CC,Fm); Gm = matrix(CC,Gm)
    # G[j,i] = sum_l A[i,l] F[j,l]  => G = F A^T
    At = Fm[:4].solve_right(Gm[:4])
    err = (Fm*At - Gm).norm()
    A = matrix(QQ,4,4,lambda i,j: At[j,i].real().nearby_rational(max_error=RealField(400)(10)^-40))
    print(" W=",W.list()," residual",err, " max imag", max(abs(t.imag()) for t in At.list()))
    return A
ops = {}
for d in divisors(N):
    if d==1 or gcd(d,N//d)!=1: continue
    A = ALmatrix(d)
    print("w_%d"%d, A.list(), "A^2=1:", A^2==1, " ideal ok (X->AX):", ideal_ok(A))
    ops["w%d"%d] = A
if N==44:
    P = qq[0].parent()
    T = matrix(QQ,[coords(P([(-1)^n*f[n] for n in range(PREC)]).add_bigoh(PREC)) for f in qq])
    # f_i(tau+1/2) = sum T[i,j] f_j(tau); point map X -> T X
    print("T", T.list(), T^2==1, ideal_ok(T))
    ops["T"] = T
save(ops, "ops_%d"%N)
