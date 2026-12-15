# Certificate data for HasStrictTrace N from the Brandt module of an Eichler order of level N/P
# in the definite quaternion algebra ramified at P (P prime, P not dividing N/P).
# Output: cert_<N>.json as in gen_data.sage, with M = N, k = 1, ds = [1], and for each chosen
# lattice i > 0 an isometry certificate modulo N from the base lattice (U, V, Y, E1, E2), so that
# the Gauss sums of the two lattices agree at every divisor of N.
import sys, json
load("isocert.sage")
N = int(sys.argv[1]); P = int(sys.argv[2]); l = int(sys.argv[3])
assert N % P == 0 and Integer(P).is_prime() and (N // P) % P != 0
Bm = BrandtModule(P, N // P)
R = Bm.right_ideals()
def gram_of(J, scale):
    e = J.basis()
    G = matrix(ZZ, matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / scale))
    return G.LLL_gram().transpose() * G * G.LLL_gram()
def counts(G, T):
    Q = QuadraticForm(ZZ, G)          # Q(v) = v^T G v / 2
    ts = [int(c) for c in Q.theta_series(T + 1).list()]
    return ts + [0] * (T + 1 - len(ts))
g = Gamma0(N).dimension_cusp_forms(2)
bound = int(ceil(Gamma0(N).index() / 6))
Tsel = l * bound + 20
pool = {}
for a in R:
    for b in R:
        G = gram_of(a * b.conjugate(), a.norm() * b.norm())
        H = N * G.inverse()
        assert G.is_symmetric() and all(G[i, i] % 2 == 0 for i in range(4)) and G.det() == N^2
        assert H in MatrixSpace(ZZ, 4, 4) and all(H[i, i] % 2 == 0 for i in range(4))
        key = tuple(counts(G, Tsel))
        if key not in pool: pool[key] = G
keys = list(pool)
base = keys[0]
chosen = [base]; V = matrix(QQ, 0, Tsel + 1)
for key in keys[1:]:
    row = matrix(QQ, 1, Tsel + 1, [key[n] - base[n] for n in range(Tsel + 1)])
    V2 = V.stack(row)
    if V2.rank() > V.rank():
        V = V2; chosen.append(key)
s = len(chosen) - 1
print("span of differences", s, "dim S2", g)
grams = [(pool[key], matrix(ZZ, N * pool[key].inverse())) for key in chosen]
def ldl(G):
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
k = int(1); ds = [int(1)]
T0 = l * bound
for attempt in range(6):
    T = max(T0, 4 * s + 10) * (attempt + 1)
    cs = [counts(G, T) for G, H in grams]
    f = [[cs[i + 1][n] - cs[0][n] for n in range(T + 1)] for i in range(s)]
    Mf = matrix(QQ, s, bound + 1, lambda i, n: f[i][n])
    Tf = matrix(QQ, s, bound + 1, lambda i, n: hecke(f[i], n))
    assert Mf.rank() == s
    Aq = Mf.solve_left(Tf).transpose()
    dA = lcm([x.denominator() for x in Aq.list()])
    A = matrix(ZZ, dA * Aq)
    degrees = []; C = matrix(QQ, s, 0)
    for n in range(1, T + 1):
        col = matrix(QQ, s, 1, [f[j][n] for j in range(s)])
        C2 = C.augment(col)
        if C2.rank() > C.rank():
            C = C2; degrees.append(n)
        if C.rank() == s: break
    if C.rank() == s and max(degrees) <= T: break
else:
    raise RuntimeError("no degrees")
Ci = C.inverse()
c = lcm([x.denominator() for x in Ci.list()])
Wl = c * (C.transpose().inverse())
assert Wl * C.transpose() == c * identity_matrix(s)
Tneed = max(l * bound, max(degrees))
trace = (A^2).trace()
assert trace > (l + 1)^2 * dA^2
certs = []
for (G, H), cnt in zip(grams, cs):
    U, D = ldl(G)
    Bv = []
    for i in range(4):
        b = 0
        while not (H[i, i] * 2 * Tneed < N * (b + 1)^2): b += 1
        Bv.append(int(b))
    certs.append({"G": [[int(x) for x in r] for r in G], "H": [[int(x) for x in r] for r in H],
                  "U": [[str(x) for x in r] for r in U], "D": [str(x) for x in D], "B": Bv,
                  "counts": cnt[:Tneed + 1]})
G0 = grams[0][0]
isos = []
for G1, H1 in grams[1:]:
    U, V, Y = iso_cert_padic(G0, G1, N)
    E1 = (U * V - 1) / N; E2 = (V * U - 1) / N
    assert E1 in MatrixSpace(ZZ, 4, 4) and E2 in MatrixSpace(ZZ, 4, 4)
    isos.append({k_: [[int(x) for x in r] for r in m_] for k_, m_ in
                 [("U", U), ("V", V), ("Y", Y), ("E1", E1), ("E2", E2)]})
out = {"N": N, "M": N, "P": P, "kind": "eichler", "l": l, "k": k, "ds": ds, "h": len(grams), "bound": bound,
       "T": int(Tneed), "A": [[int(x) for x in r] for r in A], "dA": int(dA),
       "degrees": [int(x) for x in degrees], "c": int(c),
       "W": [[int(x) for x in r] for r in Wl], "trace": int(trace), "certs": certs, "isos": isos}
json.dump(out, open("cert_%d.json" % N, "w"), default=int)
print("N", N, "P", P, "l", l, "h", len(grams), "bound", bound, "T", Tneed, "t", len(degrees), "c", c,
      "dA", dA, "trace", trace, ">", (l + 1)^2 * dA^2, "boxes", [prod(2 * b + 1 for b in x["B"]) for x in certs])
