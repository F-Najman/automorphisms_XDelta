# Isometry certificates modulo an odd squarefree N between even Gram matrices.
def canon(G, p):
    """P over GF(p) with P^T G P = diag(1,...,1,delta,0,...,0); returns (P, rank, delta)."""
    F = GF(p); A = matrix(F, G); n = A.nrows()
    basis = [vector(F, [int(i == j) for j in range(n)]) for i in range(n)]
    vs = []; ds = []
    rest = basis[:]
    while True:
        v = None
        for w in rest:
            if w * A * w != 0: v = w; break
        if v is None:
            for i in range(len(rest)):
                for j in range(i + 1, len(rest)):
                    if rest[i] * A * rest[j] != 0: v = rest[i] + rest[j]; break
                if v is not None: break
        if v is None: break
        d = v * A * v; vs.append(v); ds.append(d)
        rest = [w - (w * A * v / d) * v for w in rest]
        # drop dependent vectors
        M = matrix(F, vs + rest); keep = []
        cur = matrix(F, vs)
        for w in rest:
            if matrix(F, vs + keep + [w]).rank() > len(vs) + len(keep): keep.append(w)
        rest = keep
    rad = rest
    # canonicalize the diagonal part to (1,...,1,delta)
    r = len(vs)
    while len(vs) >= 2 and any(d != 1 for d in ds[:-1]):
        # find first index i < r-1 with d_i != 1 and combine with i+1
        i = next(k for k in range(len(ds) - 1) if ds[k] != 1)
        d1, d2 = ds[i], ds[i + 1]; e1, e2 = vs[i], vs[i + 1]
        sol = next((x, y) for x in F for y in F if d1 * x^2 + d2 * y^2 == 1)
        x, y = sol
        w1 = x * e1 + y * e2; w2 = -d2 * y * e1 + d1 * x * e2
        vs[i], vs[i + 1] = w1, w2; ds[i], ds[i + 1] = F(1), d1 * d2
    P = matrix(F, vs + rad).transpose()
    return P, r, (ds[-1] if r > 0 else F(1))
def iso_mod_p(G0, G1, p):
    """U over GF(p), invertible, with U^T G0 U = G1 (mod p)."""
    F = GF(p)
    P0, r0, d0 = canon(G0, p); P1, r1, d1 = canon(G1, p)
    assert r0 == r1, (r0, r1)
    if r0 > 0:
        q = d0 / d1
        assert q.is_square(), "discriminants differ"
        s = q.sqrt()
        P1 = copy(P1); P1.set_column(r1 - 1, P1.column(r1 - 1) * s)  # now P1^T G1 P1 has delta d1 s^2 = d0
    C0 = P0.transpose() * matrix(F, G0) * P0; C1 = P1.transpose() * matrix(F, G1) * P1
    assert C0 == C1, (C0, C1)
    U = P0 * P1.inverse()
    assert U.transpose() * matrix(F, G0) * U == matrix(F, G1)
    return U
def iso_cert(G0, G1, N):
    """Integer U, V, Y with U^T G0 U - G1 = N (Y + Y^T), U V = 1 + N*E, V U = 1 + N*E'."""
    ps = prime_divisors(N); assert N % 2 == 1 and all(N % p^2 for p in ps)
    Ups = {p: iso_mod_p(G0, G1, p) for p in ps}
    U = matrix(ZZ, 4, 4, lambda i, j: CRT([ZZ(Ups[p][i, j]) for p in ps], ps))
    Uz = matrix(Zmod(N), U); V = matrix(ZZ, Uz.inverse())
    V = V.apply_map(lambda x: x if x <= N // 2 else x - N)
    U = U.apply_map(lambda x: x if x <= N // 2 else x - N)
    X = U.transpose() * matrix(ZZ, G0) * U - matrix(ZZ, G1)
    assert all(X[i, j] % N == 0 for i in range(4) for j in range(4)) and all(X[i, i] % (2 * N) == 0 for i in range(4))
    Y = matrix(ZZ, 4, 4, lambda i, j: X[i, j] // N if i < j else (X[i, i] // (2 * N) if i == j else 0))
    assert X == N * (Y + Y.transpose())
    E1 = U * V - 1; E2 = V * U - 1
    assert all(x % N == 0 for x in E1.list() + E2.list())
    return U, V, Y
def gauss(G, a, c):
    # explicit Gauss sum sum_{v mod c} e(a v^T G v / (2c)), as a numeric complex
    Q = lambda v: (v * matrix(ZZ, G) * v) // 2
    z = CC(exp(2 * pi * I / c)); tot = CC(0)
    from itertools import product
    for v in product(range(c), repeat=4):
        tot += z ** ((a * Q(vector(ZZ, v))) % c)
    return tot

from sage.quadratic_forms.genera.normal_form import p_adic_normal_form
def iso_cert_padic(G0, G1, N):
    """As iso_cert, for any N: compare the canonical p-adic normal forms (Sage's
    p_adic_normal_form, B G B^T = D) of G0 and G1 at each prime power p^e || N and combine the
    transformations (B1^{-1} B0)^T by the Chinese remainder theorem. Every output is checked."""
    Us = []
    for p, e in factor(N):
        prec = e + 3
        D0, B0 = p_adic_normal_form(G0, p, precision=prec)
        D1, B1 = p_adic_normal_form(G1, p, precision=prec)
        assert D0 == D1, ("different local normal forms", p)
        Up = (B1.inverse() * B0).transpose()
        mod = p ** prec
        Us.append((matrix(ZZ, 4, 4, lambda i, j: ZZ(Up[i, j].lift()) % mod), mod))
    Mod = prod(m for u, m in Us)
    U = matrix(ZZ, 4, 4, lambda i, j: CRT([u[i, j] for u, m in Us], [m for u, m in Us]))
    U = U.apply_map(lambda x: x if x <= Mod // 2 else x - Mod)
    V = matrix(ZZ, matrix(Zmod(N), U).inverse())
    V = V.apply_map(lambda x: x if x <= N // 2 else x - N)
    X = U.transpose() * matrix(ZZ, G0) * U - matrix(ZZ, G1)
    assert all(X[i, j] % N == 0 for i in range(4) for j in range(4))
    assert all(X[i, i] % (2 * N) == 0 for i in range(4))
    Y = matrix(ZZ, 4, 4, lambda i, j: X[i, j] // N if i < j else (X[i, i] // (2 * N) if i == j else 0))
    assert X == N * (Y + Y.transpose())
    assert all(x % N == 0 for x in (U * V - 1).list() + (V * U - 1).list())
    return U, V, Y
