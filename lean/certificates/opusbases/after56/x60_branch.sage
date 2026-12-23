# X₀(60): the twelve branch points of X₀(60) → E = X₀(60)/w₁₅ and a finite bound (exploration for
# A03–A06; nothing here is used in Lean). Run with `sage certificates/opusbases/after56/x60_branch.sage`.
# After x60_vertex.sage: every automorphism fixes the vertex v and preserves the w₁₅-fixed
# hyperplane H = {x : xᵀ M v = 0} (M any canonical quadric with M v ≠ 0), hence permutes the twelve
# points B = C ∩ H, which span H ≅ P⁵. This script finds B over Q̄ (three Galois orbits of four),
# the 6-subsets of B lying in a hyperplane of H (68 of them), the automorphism group of that
# hypergraph (order 72), and the permutations among those induced by a projectivity of H (exactly 12).
# Since a projectivity fixing B pointwise is the identity (B contains a frame), the image of Aut in
# PGL(H) has order at most 12, and #Aut ≤ 2 · 12 = 24 = the modular count.
import itertools
N = 60; PREC = 150
R.<q> = PowerSeriesRing(QQ, default_prec=PREC)
Bs = [R(f) for f in CuspForms(Gamma0(N), 2).q_expansion_basis(PREC)]
mons = [(i, j) for i in range(7) for j in range(i, 7)]
P = matrix(QQ, [[(Bs[i]*Bs[j])[n] for n in range(PREC)] for (i, j) in mons])
K = P.left_kernel().basis_matrix()
Rx = PolynomialRing(QQ, ['x%d' % i for i in range(7)]); x = Rx.gens()
Qs = [sum(row[k]*x[i]*x[j] for k, (i, j) in enumerate(mons)) for row in K]
Ms = []
for row in K:
    M = matrix(QQ, 7, 7)
    for k, (i, j) in enumerate(mons):
        if i == j: M[i, i] += row[k]
        else: M[i, j] += row[k]/2; M[j, i] += row[k]/2
    Ms.append(M)
v = vector(QQ, [2, 0, 1, 0, -1, 0, 1])
Hv = [M for M in Ms if M*v != 0][0]*v
I = Rx.ideal(Qs + [sum(Hv[i]*x[i] for i in range(7))])
comps = I.radical().primary_decomposition()
pts = []
for c in comps:
    J = c + Rx.ideal([x[6] - 1])
    V = J.variety(QQbar)
    print("Galois orbit of", len(V), "points:", c.gens())
    pts += [vector(QQbar, [pt[xi] for xi in x]) for pt in V]
F = QQbar
M7 = matrix(F, pts)
Bspan = M7.row_space().basis_matrix()
Pc = [Bspan.transpose().solve_right(p) for p in pts]          # coordinates in H ≅ P⁵
dep = [S for S in itertools.combinations(range(12), 6) if matrix(F, [Pc[i] for i in S]).rank() <= 5]
print("hyperplane 6-subsets:", len(dep))
from sage.combinat.designs.incidence_structures import IncidenceStructure
G = IncidenceStructure(12, dep).automorphism_group()
print("hypergraph automorphisms:", G.order())
basis = [0, 1, 2, 3, 4, 5]
assert matrix(F, [Pc[i] for i in basis]).rank() == 6
Bm = matrix(F, [Pc[i] for i in basis]).transpose()
frame7 = next(r for r in range(6, 12) if all(t != 0 for t in Bm.solve_right(Pc[r])))
a = Bm.solve_right(Pc[frame7])
def realized(perm):
    D = matrix(F, [Pc[perm[i]] for i in basis]).transpose()
    if D.rank() < 6: return False
    c = D.solve_right(Pc[perm[frame7]])
    if any(t == 0 for t in c): return False
    A = D*diagonal_matrix([c[k]/a[k] for k in range(6)])*Bm.inverse()
    return all(matrix(F, [A*Pc[i], Pc[perm[i]]]).rank() <= 1 for i in range(12))
print("induced by projectivities of H:", sum(1 for g in G if realized({i: g(i) for i in range(12)})))
