# Brandt data at a prime level p: reduced Gram matrices of the norm forms of the right ideal
# classes of a maximal order in the definite quaternion algebra ramified at p and infinity,
# their theta coefficients, and the matrix of T_l on the cusp forms theta_i - theta_0.
import sys, json
p = int(sys.argv[1]); l = int(sys.argv[2])
B = BrandtModule(p)
ideals = B.right_ideals()
grams = []
for I in ideals:
    e = I.basis(); nI = I.norm()
    G = matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / nI)
    G = matrix(ZZ, G)
    G = G.LLL_gram().transpose() * G * G.LLL_gram()   # LLL-reduce the form
    assert G.is_symmetric() and all(G[i,i] % 2 == 0 for i in range(4)) and G.det() == p^2
    grams.append(G)
h = len(grams)
idx = (Gamma0(p).index())
bound = ceil(idx / 6)                      # (Gamma0 p).index <= 6 * bound
prec = l * bound + 1
def theta(G, prec):
    # r(2n) for n < prec, by enumeration with the LLL-reduced form
    Q = QuadraticForm(ZZ, G)               # Q(x) = x^T G x / ... (Sage: Q(x) = sum_{i<=j})
    return [c for c in Q.theta_series(2 * prec).list()]
def rep(G, prec):
    # count v with v^T G v = 2n, n < prec
    Q = QuadraticForm(ZZ, G)               # Hessian matrix G: Q(x) = x^T G x / 2
    ts = Q.theta_series(prec).list()
    return [int(c) for c in ts] + [0] * (prec - len(ts))
coeffs = [rep(G, prec) for G in grams]
# cusp forms f_i = theta_{i+1} - theta_0
f = [[coeffs[i+1][n] - coeffs[0][n] for n in range(prec)] for i in range(h - 1)]
def hecke(q, n):
    return q[l * n] + (l * q[n // l] if n % l == 0 else 0)
# solve T_l f_i = sum_j A[j][i] f_j on coefficients n <= bound
s = h - 1
Mf = matrix(QQ, s, bound + 1, lambda i, n: f[i][n])
Tf = matrix(QQ, s, bound + 1, lambda i, n: hecke(f[i], n))
X = Mf.solve_left(Tf)                      # Tf = X * Mf, so T f_i = sum_j X[i][j] f_j
A = X.transpose()
assert A in MatrixSpace(ZZ, s, s), A
A = matrix(ZZ, A)
print("p", p, "l", l, "h", h, "s", s, "bound", bound, "rank", Mf.rank(), "trace A^2", (A^2).trace(), "(l+1)^2", (l+1)^2)
out = {"p": p, "l": l, "bound": int(bound), "grams": [[[int(x) for x in row] for row in G] for G in grams],
       "coeffs": coeffs, "A": [[int(x) for x in row] for row in A]}
json.dump(out, open("brandt_%d_%d.json" % (p, l), "w"))
