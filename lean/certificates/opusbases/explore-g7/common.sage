# Shared helpers: integral basis of S_2(Gamma_0(N)), canonical quadrics, and the normalizer action
# (Atkin-Lehner involutions from newform data, tau -> tau + 1/h) as matrices on the basis.
# load("common.sage") then  D = setup(N)
from sage.all import *

def int_basis(N, prec):
    S = CuspForms(Gamma0(N), 2)
    B = S.q_expansion_basis(prec)
    M = matrix(QQ, [[f[n] for n in range(prec)] for f in B])
    M = M * lcm([c.denominator() for c in M.list()])
    M = M.change_ring(ZZ).row_module().saturation().basis_matrix().echelon_form()
    return M  # rows = q-expansion coefficients a_0..a_{prec-1}

def newform_pieces(N, prec):
    """List of (M, d, rows) where rows span (over Q) the forms g(d tau), g in the Galois orbit of a newform of level M."""
    pieces = []
    for M in divisors(N):
        for f in CuspForms(Gamma0(M), 2).newforms('a'):
            K = f.hecke_eigenvalue_field()
            r = K.degree()
            coeffs = [f[n] for n in range(prec)]
            comp = [[(K(c).list() + [0]*r)[j] if r > 1 else QQ(c) for c in coeffs] for j in range(r)]
            # AL eigenvalues at primes dividing M
            eps = {}
            for p in prime_divisors(M):
                eps[p] = f.atkin_lehner_eigenvalue(p ** M.valuation(p))
            for d in divisors(N // M):
                rows = []
                for j in range(r):
                    v = [0]*prec
                    for n in range(prec):
                        if n * d < prec: v[n*d] = comp[j][n]
                    rows.append(v)
                pieces.append({'M': M, 'd': d, 'rows': rows, 'eps': eps, 'comp': comp})
    return pieces

def al_matrix(N, Q, basis, pieces, prec):
    """Matrix of W_Q on the row basis (row convention: new_row_coords = coords * W)."""
    g = basis.nrows()
    # coordinates of all piece rows in the basis
    allrows = []
    images = []
    for P in pieces:
        M, d = P['M'], P['d']
        # d' and scalar
        dp = d; c = QQ(1)
        for p in prime_divisors(Q):
            a = N.valuation(p); b = M.valuation(p); e = d.valuation(p)
            dp = dp // p**e * p**(a - b - e)
            c *= P['eps'].get(p, 1) * QQ(p) ** (a - b - 2*e)
        for j, comp in enumerate(P['comp']):
            src = P['rows'][j]
            tgt = [0]*prec
            for n in range(prec):
                if n * dp < prec: tgt[n*dp] = c * comp[n]
            allrows.append(src); images.append(tgt)
    A = matrix(QQ, allrows); Bm = matrix(QQ, images)
    Bas = basis.change_ring(QQ)
    T = A.solve_left(Bas)            # Bas = T * A  (exact: A has full precision)
    W = T * Bm                        # images of the basis rows (correct in columns n with n*d' < prec)
    piv = Bas.pivots()
    Wc = matrix(QQ, [[w[p] for p in piv] for w in W.rows()]) * Bas.matrix_from_columns(piv).inverse()
    return Wc

def shift_matrix(basis, h, F):
    """tau -> tau + 1/h: a_n -> zeta_h^n a_n, over the field F containing zeta_h."""
    z = F.zeta(h) if h > 2 else F(-1)
    Bas = basis.change_ring(F)
    W = matrix(F, [[z**n * r[n] for n in range(len(r))] for r in Bas.rows()])
    piv = Bas.pivots()
    return matrix(F, [[w[p] for p in piv] for w in W.rows()]) * Bas.matrix_from_columns(piv).inverse()

def quadrics(basis, R):
    g = basis.nrows(); prec = basis.ncols()
    PS = PowerSeriesRing(QQ, 'q', default_prec=prec)
    fs = [PS(list(r)).add_bigoh(prec) for r in basis.rows()]
    xs = R.gens()
    pairs = [(i, j) for i in range(g) for j in range(i, g)]
    M2 = matrix(QQ, [[(fs[i]*fs[j])[n] for n in range(prec)] for i, j in pairs])
    K2 = M2.left_kernel().basis_matrix().echelon_form()
    out = []
    for row in K2.rows():
        q = sum(c * xs[i]*xs[j] for c, (i, j) in zip(row, pairs))
        q = q * lcm([c.denominator() for c in q.coefficients()])
        q = q / gcd([ZZ(c) for c in q.coefficients()])
        out.append(q)
    return out

def act(q, A, R):
    """Substitute x -> A x (A acting on column coordinate vectors) into the polynomial q."""
    xs = vector(R, R.gens())
    ys = A.change_ring(R) * xs
    return q(*ys)

def preserves(quads, A, R):
    I = R.ideal(quads)
    return all(act(q, A, R) in I for q in quads)
