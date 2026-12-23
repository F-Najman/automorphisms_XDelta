# End-to-end count for N = 98 over F_p: Q_S (singular sextic del Pezzo) -> Lie algebra L ->
# canonical flag <v*> < n^3V < n^2V < nV = H* (n = [L,L]) -> the 4 points C cap H*.
# For each permutation pi of the 4 points, solve for A (mod scalars) with A v* ~ v*, A P_i ~ P_pi(i),
# A preserving the flag and span(Q).  The total must be 4.     usage: sage count98.sage [p]
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = 98
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']; T = load(os.path.join(here, 'dp6_%d.sobj' % N))
def br(a, b): return a*b - b*a
Ds = T['Ds']
n = [matrix(QQ, g, g, list(v)) for v in matrix(QQ, [br(a, b).list() for a in Ds for b in Ds]).row_space().basis()]
V = QQ^g
def img(ms, U): return sum([(U.basis_matrix()*m.transpose()).row_space() for m in ms], V.subspace([]))
flag = [V]
while flag[-1].dimension() > 1: flag.append(img(n, flag[-1]))
vstar = flag[-1].basis()[0]; Hs = flag[1]
eq = matrix(QQ, Hs.basis()).right_kernel().basis()[0]
ps = [ZZ(sys.argv[1])] if len(sys.argv) > 1 else [p for p in primes(200, 3000)]
for p in ps:
    F = GF(p)
    R = PolynomialRing(F, ['x%d' % i for i in range(g)]); xs = R.gens()
    Q = [R(q) for q in D['quads']]
    J = R.ideal(Q + [sum(F(c)*x for c, x in zip(eq, xs)), xs[g-1] - 1])
    try:
        pts = [vector(F, [P[x] for x in xs]) for P in J.radical().variety()]
    except Exception:
        continue
    # projective points: normalize
    proj = []
    for P in pts:
        if P == 0: continue
        i = next(k for k in range(g) if P[k] != 0); P = P / P[i]
        if P not in proj: proj.append(P)
    if len(proj) == 4: break
print("p =", p, " points of C on H*:", len(proj))
F = GF(p)
Hm = [matrix(F, g, g, lambda i, j: R(q).derivative(xs[i]).derivative(xs[j])) for q in D['quads']]
def symvec(M): return vector([M[i, j] for i in range(g) for j in range(i, g)])
Span = matrix(F, [symvec(h) for h in Hm]).row_space()
Compl = Span.basis_matrix().right_kernel_matrix()
flagF = [U.change_ring(F) if hasattr(U, 'change_ring') else U for U in flag]
flagF = [(F^g).subspace([v.change_ring(F) for v in U.basis()]) for U in flag]
total = 0
for perm in itertools.permutations(range(4)):
    # unknown A (g x g) and scalars mu_0..mu_4 ; linear conditions
    S = PolynomialRing(F, ['a%d_%d' % (i, j) for i in range(g) for j in range(g)] + ['m%d' % k for k in range(5)])
    A = matrix(S, g, g, S.gens()[:g*g]); mu = S.gens()[g*g:]
    sv = lambda v: vector(S, [S(F(c)) for c in v])
    lin = list(A*sv(vstar) - mu[0]*sv(vstar))
    for i in range(4): lin += list(A*sv(proj[i]) - mu[i+1]*sv(proj[perm[i]]))
    for U in flagF[1:-1]:
        ann = U.basis_matrix().right_kernel_matrix()   # forms vanishing on U... rows r with r.u = 0
        Cm = matrix(F, U.basis()).right_kernel_matrix()
        for u in U.basis():
            lin += list(Cm.change_ring(S) * (A * sv(u)))
    quad = []
    for h in Hm:
        quad += list(Compl.change_ring(S) * symvec(A.transpose()*h.change_ring(S)*A))
    I = S.ideal(lin + quad + [mu[0] - 1])
    I = I.saturation(S.ideal(prod(mu)))[0]
    if I == S.ideal(1): continue
    I = I + S.ideal([A.det()*S.gens()[-1] - 1]) if False else I
    d = I.dimension()
    print("  pi", perm, ": dimension", d, (" #solutions %d" % I.vector_space_dimension()) if d == 0 else "")
    if d == 0: total += I.vector_space_dimension()
print("total:", total)
