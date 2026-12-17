# X_0(57): details of the proof chain.
R.<x0,x1,x2,x3,x4> = PolynomialRing(QQ)
Q1 = -x1^2 + 12*x3^2 + x4^2
Q2 = -x0*x2 - 2*x0*x3 + x1*x4
Q3 = x0^2 + 2*x1^2 - 3*x2^2 + 4*x2*x3
Qs = [Q1, Q2, Q3]; X = R.gens()
def gram(Q, vars=X):
    return matrix(QQ, len(vars), len(vars), lambda i, j: Q.derivative(vars[i]).derivative(vars[j]) / 2)
# ---------- (K) kernel lemma data: rank-4 members with explicit vertices
print("--- kernel lemma: rank-4 quadrics with vertex in L = <e1,e4> and in Pi = <e0,e2,e3>")
def vertex(lam):
    G = sum(l * gram(Q) for l, Q in zip(lam, Qs))
    K = G.right_kernel()
    return G.rank(), K.basis()
for lam in [(0,0,1), (2,0,1), (1,-2,1), (1,2,1)]:
    print("   lambda =", lam, " rank, kernel:", vertex(lam))
L.<l1,l2,l3> = PolynomialRing(QQ)
C3 = 3*l1*l2^2 - 5*l2^2*l3 + 36*l1*l3^2 + 4*l3^3
found = []
for tn in range(-6, 7):
    for td in range(1, 5):
        if gcd(tn, td) != 1: continue
        tt = QQ(tn) / td
        lam = vector(QQ, [(5*tt - 4*tt^3) / (3 + 36*tt^2), 1, tt])
        lam = lam * lcm([c.denominator() for c in lam])
        assert C3(*lam) == 0
        rk, ker = vertex(lam)
        if rk == 4:
            v = ker[0]; v = v * lcm([c.denominator() for c in v]); v = v / gcd([ZZ(c) for c in v])
            found.append((max(abs(c) for c in list(lam) + list(v)), tuple(lam), tuple(v)))
found.sort()
for f in found[:10]: print("   size", f[0], " lambda =", f[1], " vertex =", f[2])
rk, ker = vertex((-1, 0, 9)); print("   lambda = (-1,0,9): rank, kernel", rk, ker)
# pick 4 vertices in Pi in general position
import itertools
cands = [((-1,0,9),) + (tuple(vertex((-1,0,9))[1][0]),)] + [(f[1], f[2]) for f in found[:12]]
def proj(v): return vector(QQ, [v[0], v[2], v[3]])
best = None
for quad in itertools.combinations(cands, int(4)):
    vs = [proj(q[1]) for q in quad]
    if all(matrix(QQ, [vs[i] for i in tr]).det() != 0 for tr in itertools.combinations(range(4), int(3))):
        best = quad; break
print("   four vertices in general position in P(Pi):"); [print("      lambda", q[0], " vertex", q[1]) for q in best]
# ---------- rank-1 members of the q-net
print("--- q-net on Pi = (x0,x2,x3): 2x2 minors of the Gram matrix")
Pi = (x0, x2, x3)
qs = [Q.subs({x1: 0, x4: 0}) for Q in Qs]; rs = [Q.subs({x0: 0, x2: 0, x3: 0}) for Q in Qs]
print("   q_i =", qs, "   r_i =", rs)
GP = sum(l * gram(q, Pi).change_ring(L) for l, q in zip((l1, l2, l3), qs))
print("   Gram(q_lambda) =", GP.rows())
mins = GP.minors(2); print("   2x2 minors:", mins)
print("   radical of minors ideal:", L.ideal(mins).radical().gens())
# ---------- adapted basis of the net: N+ = Q1+2Q2+Q3, N0 = Q1, N- = Q1-2Q2+Q3 ; y+ = x4+x1, y- = x4-x1
print("--- adapted basis")
Np = Q1 + 2*Q2 + Q3; N0 = Q1; Nm = Q1 - 2*Q2 + Q3
for nm, Nq in [("N+", Np), ("N0", N0), ("N-", Nm)]:
    print("   ", nm, "=", Nq, "   r-part:", Nq.subs({x0:0,x2:0,x3:0}).factor(), "  q-part:", Nq.subs({x1:0,x4:0}))
M.<m1,m2,m3> = PolynomialRing(QQ)
GM = m1*gram(Np.subs({x1:0,x4:0}), Pi).change_ring(M) + m2*gram(N0.subs({x1:0,x4:0}), Pi).change_ring(M) + m3*gram(Nm.subs({x1:0,x4:0}), Pi).change_ring(M)
c = GM.det(); print("   cubic c(m1,m2,m3) = det(m1 n+ + m2 n0 + m3 n-) =", c)
print("   monomials with torus weight w = j + 2k (m1^i m2^j m3^k):", sorted((e[1] + 2*e[2], str(mon), cf) for e, mon, cf in zip(c.exponents(), c.monomials(), c.coefficients())))
# ---------- sextic in diagonal coordinates
S.<U,V> = PolynomialRing(QQ)
u = (U + V)/2; v = (U - V)/2
Phat = 64*(19*u^6 + 43*u^4*v^2 + u^2*v^4 + v^6)
print("--- sextic in (U,V) = (u+v,u-v):", Phat, "  content", Phat.content())
# ---------- full group check by Groebner: A = A_Pi (+) A_L preserving the net
print("--- brute-force check: all block matrices preserving the net (diag case and antidiag case in y+-)")
for case in ("diag", "antidiag"):
    B = PolynomialRing(QQ, ['a%d%d' % (i, j) for i in range(3) for j in range(3)] + ['a', 'd'], order='degrevlex')
    AP = matrix(B, 3, 3, B.gens()[:9]); a, d = B.gens()[9:]
    BX.<X0,X2,X3,Yp,Ym> = PolynomialRing(B)
    # coordinates: x1 = (Yp - Ym)/2, x4 = (Yp + Ym)/2
    def toY(Q): return Q(X0, (Yp - Ym)/2, X2, X3, (Yp + Ym)/2)
    NN = [toY(Np), toY(N0), toY(Nm)]
    img = list(AP * vector(BX, [X0, X2, X3]))
    if case == "diag":
        sub = {X0: img[0], X2: img[1], X3: img[2], Yp: a*Yp, Ym: d*Ym}; mult = [a^2, a*d, d^2]; tgt = [0, 1, 2]
    else:
        sub = {X0: img[0], X2: img[1], X3: img[2], Yp: a*Ym, Ym: d*Yp}; mult = [a^2, a*d, d^2]; tgt = [2, 1, 0]
    eqs = []
    for i in range(3):
        diff = NN[i].subs(sub) - mult[i] * NN[tgt[i]]
        eqs += diff.coefficients()
    eqs.append(a - 1)   # projective normalisation a = 1
    J = B.ideal(eqs)
    print("   case", case, ": dim", J.dimension(), " number of solutions (a=1):", J.vector_space_dimension() if J.dimension() == 0 else "inf")
    if J.dimension() == 0:
        for Pc in J.minimal_associated_primes(): print("        ", Pc.groebner_basis())
