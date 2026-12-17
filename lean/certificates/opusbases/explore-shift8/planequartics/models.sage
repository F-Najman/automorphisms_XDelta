# Canonical models of X_0(N), N in {34,43,45,57}, in Atkin-Lehner-adapted coordinates.
# AL matrices on S_2 are computed numerically from q-expansions (f|W_Q evaluated at points of H)
# and rationalised; the result is checked (W^2 = 1, rational entries with small denominators).
import sys
def AL_matrix(N, Q, B, prec):
    # W_Q = [[Q a, b],[N c, Q d]], det = Q
    CC_ = ComplexField(300)
    Q = ZZ(Q); N = ZZ(N)
    M = N // Q
    # need Q*a*d - M*b*c = 1 ; take c = 1: Q a d - M b = 1
    g_, a, mb = xgcd(Q, M)   # Q*a + M*mb = 1
    assert g_ == 1
    d = 1; b = -mb; c = 1
    assert Q*a*d - M*b*c == 1
    g = len(B)
    def ev(f, tau):
        q = exp(2*CC_.pi()*CC_.0*tau)
        return sum(CC_(f[n]) * q**n for n in range(1, prec))
    pts = []
    y0 = sqrt(RealField(300)(Q)) / N
    for j in range(g + 2):
        tau = CC_(-QQ(Q*d)/N + QQ(3*j*j - 2*j + 1)/(31*N), y0 * (1 + QQ(j)/9 + QQ(j*j)/50))
        pts.append(tau)
    A = matrix(CC_, [[ev(f, tau) for tau in pts] for f in B])          # g x npts
    def Wact(f, tau):
        den = N*c*tau + Q*d
        return Q * den**(-2) * ev(f, (Q*a*tau + b)/den)
    Bm = matrix(CC_, [[Wact(f, tau) for tau in pts] for f in B])
    # Bm = Wmat * A  (rows: f_i|W = sum_j W_ij f_j)
    X = A.transpose().solve_right(Bm.transpose(), check=False) if False else None
    # least squares via first g points
    A1 = A.matrix_from_columns(range(g)); B1 = Bm.matrix_from_columns(range(g))
    Wm = B1 * A1.inverse()
    Wq = matrix(QQ, g, g, [QQ(Wm[i, j].real().nearby_rational(max_denominator=10**6)) for i in range(g) for j in range(g)])
    err = max(abs(Wm[i, j] - Wq[i, j]) for i in range(g) for j in range(g))
    res = max(abs(x) for x in (matrix(CC_, Wq) * A - Bm).list())
    if Wq**2 != 1:
        print("WARNING W^2 != 1", Wq, err, res)
    return Wq, err, res

def AL_adapted_basis(N, prec=600):
    S = CuspForms(Gamma0(N), 2)
    B = [f.q_expansion(prec) for f in S.basis()]
    g = S.dimension()
    Qs = [p**ZZ(N).valuation(p) for p in ZZ(N).prime_factors()]
    mats = {}
    for Q in Qs:
        Wq, err, res = AL_matrix(N, Q, B, prec)
        mats[Q] = Wq
        print("   W_%d on S_2 basis:" % Q, Wq.rows(), " rationalisation error %.2e, residual %.2e" % (err, res))
    V = QQ**g
    spaces = [((), V)]
    for Q in Qs:
        new = []
        for (sg, W) in spaces:
            for e in [1, -1]:
                K = (mats[Q] - e).left_kernel().intersection(W)
                if K.dimension() > 0:
                    new.append((sg + (e,), K))
        spaces = new
    out = []
    for (sg, W) in spaces:
        for v in W.basis():
            v = v * v.denominator()
            f = sum(v[i] * B[i] for i in range(g))
            out.append((sg, v, f))
    return Qs, out

def relations(forms, deg, prec):
    g = len(forms)
    R = PolynomialRing(QQ, ['x%d' % i for i in range(g)])
    mons = list(R.monomials_of_degree(deg))
    rows = []
    for m in mons:
        e = m.exponents()[0]
        f = prod(forms[i]**e[i] for i in range(g))
        rows.append([f[j] for j in range(prec)])
    M = matrix(QQ, rows)
    K = M.left_kernel()
    rels = []
    for v in K.basis():
        v = v * v.denominator()
        v = v / gcd(list(v))
        rels.append(sum(v[i] * mons[i] for i in range(len(mons))))
    return R, rels

if __name__ == "__main__":
    for N in [34, 43, 45, 57]:
        prec = 600
        print("N =", N)
        Qs, out = AL_adapted_basis(N, prec)
        print("   AL prime powers", Qs)
        for (sg, v, f) in out:
            print("   signs", sg, " vec", v, " f =", f.truncate(10))
        forms = [f.truncate(150) + O(f.parent().gen()**150) for (_, _, f) in out]
        deg = 4 if len(forms) == 3 else 2
        R, rels = relations(forms, deg, 145)
        print("   relations of degree", deg, ":")
        for r in rels:
            print("     ", r)
        sys.stdout.flush()
