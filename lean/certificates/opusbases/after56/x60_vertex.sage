# X₀(60): the canonical quadrics and the vertex of the bielliptic cone (exploration for items A02-A05;
# nothing here is used in Lean). Run with `sage certificates/opusbases/after56/x60_vertex.sage`.
# 1. S₂(Γ₀(60)) has dimension 7; the products of its q-expansion basis have rank 18, so there are
#    10 independent quadrics (genus 7, not trigonal).
# 2. On modular symbols, w₁₅ has a one-dimensional fixed space (trace −5): X₀(60)/w₁₅ has genus 1.
# 3. For p ∈ ℂ⁷ let I₂(p) be the quadrics singular at p. The locus dim I₂(p) ≥ 6 is the single
#    point v = (2, 0, 1, 0, −1, 0, 1) (coordinates dual to the Sage basis), with dim I₂(v) = 9.
#    So v is intrinsic: every automorphism fixes it, w₁₅ is central and the action is block-diagonal.
N = 60; PREC = 150
R.<q> = PowerSeriesRing(QQ, default_prec=PREC)
B = [R(f) for f in CuspForms(Gamma0(N), 2).q_expansion_basis(PREC)]
mons = [(i, j) for i in range(7) for j in range(i, 7)]
P = matrix(QQ, [[(B[i]*B[j])[n] for n in range(PREC)] for (i, j) in mons])
print("rank of the products", P.rank())
K = P.left_kernel().basis_matrix()
Ms = []
for row in K:
    M = matrix(QQ, 7, 7)
    for k, (i, j) in enumerate(mons):
        if i == j: M[i, i] += row[k]
        else: M[i, j] += row[k]/2; M[j, i] += row[k]/2
    Ms.append(M)
print("quadrics", len(Ms))
MS = ModularSymbols(Gamma0(N), 2, sign=1).cuspidal_subspace()
for d in [3, 4, 5, 12, 15, 20, 60]:
    W = MS.atkin_lehner_operator(d).matrix()
    print("w", d, "trace", W.trace(), "fixed dim", (W - 1).kernel().dimension())
Rp = PolynomialRing(QQ, ['p%d' % i for i in range(7)]); p = vector(Rp.gens())
NM = matrix(Rp, [list(M*p) for M in Ms]).transpose()
for r in [2, 3, 4, 5]:
    I = Rp.ideal(NM.minors(r))
    print("rank <", r, ":", [c.gens() for c in I.radical().primary_decomposition()])
v = vector(QQ, [2, 0, 1, 0, -1, 0, 1])
print("dim I2(v) =", 10 - matrix(QQ, [list(M*v) for M in Ms]).rank())
