# End-to-end count for N = 80, 100: every linear map preserving the canonical quadrics and the
# del Pezzo subspace Q_S normalizes the torus, hence is monomial in toric coordinates.  For each
# permutation of the 7 weights induced by an affine symmetry of the weight hexagon, count the diagonal
# parts t (projectively, over Qbar) such that P_sigma diag(t) preserves span(Q).  The total must be
# the modular count (48 for 80, 12 for 100).   usage: sage count_dp6.sage N
import sys, os, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
N = ZZ(sys.argv[1])
D = load(os.path.join(here, 'data_%d.sobj' % N)); g = D['g']
T = load(os.path.join(here, 'toric_%d.sobj' % N))
Ry = PolynomialRing(QQ, ['y%d' % i for i in range(g)]); ys = Ry.gens()
QSy = [Ry(s) for s in T['QSy']]; qC = Ry(T['qC'])
Qy = QSy + [qC]
w = [vector(QQ, v) for v in T['w']]
# affine symmetries of the weight set: permutations sigma with w[sigma(i)] = M w[i] + c
syms = []
for perm in itertools.permutations(range(g)):
    # solve for affine map using three non-collinear points
    A = matrix(QQ, [list(w[i]) + [1] for i in range(g)])
    B = matrix(QQ, [list(w[perm[i]]) for i in range(g)])
    try:
        X = A.solve_right(B)
    except ValueError:
        continue
    if A * X == B and matrix(QQ, X[:2, :2]).det() != 0: syms.append(perm)
print("N", N, ": affine symmetries of the 7 weights:", len(syms))
mons = sorted(set(m for q in Qy for m in q.monomials()) | set(ys[i]*ys[j] for i in range(g) for j in range(i, g)), reverse=True)
mons = [ys[i]*ys[j] for i in range(g) for j in range(i, g)]
Span = matrix(QQ, [[q.monomial_coefficient(m) for m in mons] for q in Qy])
Compl = Span.right_kernel_matrix()      # rows annihilating span(Q) (w.r.t. the standard pairing)
St = PolynomialRing(QQ, ['t%d' % i for i in range(g)]); ts = St.gens()
total = 0
for perm in syms:
    # A e_j = t_j e_{perm(j)}  ->  substitution y_i -> (A y)_i ; (A y)_{perm(j)} = t_j y_j
    RR = PolynomialRing(St, ['y%d' % i for i in range(g)]); yy = RR.gens()
    img = [0]*g
    for j in range(g): img[perm[j]] = ts[j] * yy[j]
    eqs = []
    for q in Qy:
        qa = RR(q)(*img)
        v = vector(St, [qa.monomial_coefficient(RR(m)) for m in mons])
        eqs += list(Compl.change_ring(St) * v)
    I = St.ideal(eqs).saturation(St.ideal(prod(ts)))[0]
    if I == St.ideal(1): continue
    I = I + St.ideal(ts[0] - 1) if True else I      # projective normalization (t_0 != 0 on the saturation)
    n = I.vector_space_dimension() if I.dimension() == 0 else None
    print("  sigma", perm, ": #diagonal parts =", n)
    total += n
print("N", N, ": total number of linear automorphisms (mod scalars) =", total)
