# Write span(Q, torus derivatives g_D of the extra quadric) as Magma input quads_G<N>.m (rank-two search: ./mrun.sh rank3.m G80 p:=97 R:=2).
# export span(Q, g_D) quadrics for Magma rank-2 search
import sys
for N in [80, 100, 98]:
    D = load('data_%d.sobj' % N); g = D['g']; T = load('dp6_%d.sobj' % N)
    R = PolynomialRing(QQ, ['x%d' % i for i in range(g)]); xs = R.gens()
    Q = [R(q) for q in D['quads']]; nq = len(Q)
    H = [matrix(QQ, g, g, lambda i, j: q.derivative(xs[i]).derivative(xs[j])) for q in Q]
    QS = T['QS'].row_space()
    cC = next(e for e in identity_matrix(QQ, nq).rows() if e not in QS)
    HC = sum(ci*h for ci, h in zip(cC, H))
    I7 = identity_matrix(QQ, g)
    X = vector(R, xs)
    gs = [(d.change_ring(R)*X) * HC.change_ring(R) * X for d in T['Ds'] if d not in matrix(QQ,[I7.list()]).row_space()]
    allq = Q + gs
    M = matrix(QQ, [[q.monomial_coefficient(xs[i]*xs[j]) for i in range(g) for j in range(i, g)] for q in allq])
    B = M.row_space().basis()
    names = ",".join("x%d" % i for i in range(g))
    with open('quads_G%d.m' % N, 'w') as f:
        f.write("g := %d;\nfunction Quads(F)\n  P<%s> := PolynomialRing(F, %d);\n  return P, [\n" % (g, names, g))
        mons = [xs[i]*xs[j] for i in range(g) for j in range(i, g)]
        f.write(",\n".join("    %s" % str(sum(c*m for c, m in zip(b, mons))).replace(' ', '') for b in B))
        f.write("\n  ];\nend function;\n")
    print(N, "span dim", len(B))
