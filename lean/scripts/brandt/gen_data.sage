# Certificate data for HasStrictTrace N from the Brandt module of a prime level M | N.
# Output: brandt_cert_<N>.json with, for each ideal class j: Gram matrix G_j (LLL-reduced norm form),
# H_j = M * G_j^{-1} (integral, even diagonal), an exact LDL^T certificate G_j = U^T diag(D) U,
# box bounds B_j for norms <= 2T, the counts r_j(2n) for n <= T; the cusp family
# f_i = theta_{i+1} - theta_0 with Hecke matrix A for T_l (checked to the Sturm bound),
# degeneracy divisors ds, degrees and an integer left inverse W with scalar c.
import sys, json
N = int(sys.argv[1]); M = int(sys.argv[2]); l = int(sys.argv[3])
assert M.is_prime() if hasattr(M, 'is_prime') else Integer(M).is_prime()
ds = [int(d) for d in divisors(N // M)]
k = len(ds)
Bm = BrandtModule(M)
R = Bm.right_ideals()
def gram_of(J, scale):
    e = J.basis()
    G = matrix(ZZ, matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / scale))
    return G.LLL_gram().transpose() * G * G.LLL_gram()
def counts(G, T):
    Q = QuadraticForm(ZZ, G)          # Q(v) = v^T G v / 2
    ts = [int(c) for c in Q.theta_series(T + 1).list()]
    return ts + [0] * (T + 1 - len(ts))
# pool of Eichler lattices I_i * conj(I_j), deduplicated by theta series
g = Gamma0(M).dimension_cusp_forms(2)
bound = int(ceil(Gamma0(M).index() / 6))
Tsel = l * bound + 20
pool = {}
for a in R:
    for b in R:
        J = a * b.conjugate()
        G = gram_of(J, a.norm() * b.norm())
        assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(4)) and G.det() == M^2
        key = tuple(counts(G, Tsel))
        if key not in pool: pool[key] = G
keys = list(pool)
# choose theta_0 and g further lattices with independent differences
base = keys[0]
chosen = [base]; V = matrix(QQ, 0, Tsel + 1)
for key in keys[1:]:
    row = matrix(QQ, 1, Tsel + 1, [key[n] - base[n] for n in range(Tsel + 1)])
    V2 = V.stack(row)
    if V2.rank() > V.rank():
        V = V2; chosen.append(key)
    if V.rank() == g: break
assert V.rank() == g, (V.rank(), g)
grams = []
for key in chosen:
    G = pool[key]; H = M * G.inverse()
    assert H in MatrixSpace(ZZ, 4, 4) and all(H[i, i] % 2 == 0 for i in range(4))
    grams.append((G, matrix(ZZ, H)))
h = len(grams); s = h - 1
def ldl(G):
    # G = U^T diag(D) U, U upper unitriangular, exact
    n = 4; A = [[QQ(G[i, j]) for j in range(n)] for i in range(n)]
    U = [[QQ(int(i == j)) for j in range(n)] for i in range(n)]; D = [QQ(0)] * n
    for i in range(n):
        D[i] = A[i][i] - sum(U[m][i] ** 2 * D[m] for m in range(i))
        assert D[i] > 0
        for j in range(i + 1, n):
            U[i][j] = (A[i][j] - sum(U[m][i] * U[m][j] * D[m] for m in range(i))) / D[i]
    return U, D
def hecke(q, n):
    return q[l * n] + (l * q[n // l] if n % l == 0 else 0)
# first pass with T0 to find A and the degrees
T0 = l * bound
for attempt in range(6):
    T = max(T0, 4 * k * s + 10) * (attempt + 1)
    cs = [counts(G, T) for G, H in grams]
    f = [[cs[i + 1][n] - cs[0][n] for n in range(T + 1)] for i in range(s)]
    Mf = matrix(QQ, s, bound + 1, lambda i, n: f[i][n])
    Tf = matrix(QQ, s, bound + 1, lambda i, n: hecke(f[i], n))
    Aq = Mf.solve_left(Tf).transpose()
    assert Mf.rank() == s
    dA = lcm([x.denominator() for x in Aq.list()])
    A = matrix(ZZ, dA * Aq)
    rows = [(i, j) for i in range(k) for j in range(s)]
    def dc(r, n):
        i, j = r
        return f[j][n // ds[i]] if n % ds[i] == 0 else 0
    degrees = []; C = matrix(QQ, len(rows), 0)
    for n in range(1, T + 1):
        col = matrix(QQ, len(rows), 1, [dc(r, n) for r in rows])
        C2 = C.augment(col)
        if C2.rank() > C.rank():
            C = C2; degrees.append(n)
        if C.rank() == len(rows): break
    if C.rank() == len(rows) and max(degrees) <= T: break
else:
    raise RuntimeError("no degrees")
Ci = C.inverse()
c = lcm([x.denominator() for x in Ci.list()])
# orientation used in Lean: sum_l W[i][l] * C[j][l] = c * delta_ij, i.e. W * C^T = c * I
Wl = c * (C.transpose().inverse())     # W * C^T = c I  <=>  W = c (C^T)^{-1}
assert Wl * C.transpose() == c * identity_matrix(len(rows))
Tneed = max(l * bound, max(degrees))
trace = k * (A^2).trace()
assert trace > (l + 1)^2 * dA^2
certs = []
for (G, H), cnt in zip(grams, cs):
    U, D = ldl(G)
    Bv = []
    for i in range(4):
        b = 0
        while not (H[i, i] * 2 * Tneed < M * (b + 1)^2): b += 1
        Bv.append(int(b))
    certs.append({"G": [[int(x) for x in r] for r in G], "H": [[int(x) for x in r] for r in H],
                  "U": [[str(x) for x in r] for r in U], "D": [str(x) for x in D], "B": Bv,
                  "counts": cnt[:Tneed + 1]})
out = {"N": N, "M": M, "l": l, "k": k, "ds": ds, "h": h, "bound": bound, "T": int(Tneed),
       "A": [[int(x) for x in r] for r in A], "dA": int(dA), "degrees": [int(x) for x in degrees], "c": int(c),
       "W": [[int(x) for x in r] for r in Wl], "trace": int(trace), "certs": certs}
json.dump(out, open("cert_%d.json" % N, "w"))
print("N", N, "M", M, "l", l, "k", k, "h", h, "bound", bound, "T", Tneed, "t", len(degrees), "c", c,
      "dA", dA, "trace", trace, ">", (l + 1)^2 * dA^2, "boxes", [prod(2 * b + 1 for b in x["B"]) for x in certs])
