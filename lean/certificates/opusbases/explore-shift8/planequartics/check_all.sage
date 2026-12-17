# Independent re-verification of the four models and of small auxiliary facts.
prec = 400
data = {
 34: ([(1,1,0), (1,1,-2), (1,-3,0)], "plane"),
 43: ([(1,-2,-2), (1,0,0), (0,1,-1)], "plane"),
 45: ([(1,-1,2), (1,1,0), (1,-1,-4)], "plane"),
 57: ([(1,-2,-1,2,-3), (1,0,1,-2,3), (1,0,1,0,-1), (0,1,0,-1,-1), (1,0,-5,-2,3)], "net"),
}
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
R5.<x0,x1,x2,x3,x4> = PolynomialRing(QQ)
net57 = [-x1^2 + 12*x3^2 + x4^2, -x0*x2 - 2*x0*x3 + x1*x4, x0^2 + 2*x1^2 - 3*x2^2 + 4*x2*x3]
for N, (vecs, kind) in data.items():
    S = CuspForms(Gamma0(N), 2)
    B = [f.q_expansion(prec) for f in S.basis()]
    xs = [sum(c*b for c, b in zip(v, B)) for v in vecs]
    idx = N * prod(1 + 1/p for p in prime_divisors(N))
    print("N =", N, " genus", S.dimension(), " index", idx)
    for i, f in enumerate(xs): print("    x%d =" % i, f.add_bigoh(10))
    if kind == "plane":
        val = quartics[N](*xs)
        print("    F(x0,x1,x2) vanishes to q-order >=", val.valuation(), " (Sturm bound for weight 8:", floor(8*idx/12), ")")
        F = quartics[N]
        J = T.ideal([F.derivative(v) for v in (x, y, z)])
        print("    smooth:", J.radical() == T.ideal([x, y, z]) or J.dimension() == 0, "  x^5,y^5,z^5 in Jacobian ideal:", [m in J for m in (x^5, y^5, z^5)], " degree-4 monomials not in J:", [m for m in T.monomials_of_degree(4) if m not in J][:3])
        # dimension of the space of quartics vanishing: must be 1
    else:
        for Q in net57:
            val = Q(*xs); print("    quadric", Q, "vanishes to q-order >=", val.valuation(), " (Sturm bound for weight 4:", floor(4*idx/12), ")")
        I = R5.ideal(net57)
        print("    affine cone dimension", I.dimension(), " Hilbert polynomial", I.hilbert_polynomial())
        Jm = matrix(R5, [[Q.derivative(v) for v in R5.gens()] for Q in net57])
        sing = I + R5.ideal(Jm.minors(3))
        print("    singular locus empty:", sing.radical() == R5.ideal(R5.gens()) or sing.dimension() <= 0)
    # Atkin-Lehner eigenvalues through modular symbols
    MS = ModularSymbols(N, 2, sign=1).cuspidal_subspace()
    for Qd in [d for d in divisors(N) if d > 1 and gcd(d, N // d) == 1]:
        W = MS.atkin_lehner_operator(Qd).matrix()
        print("    W_%d on S_2: eigenvalue multiplicities (+1,-1) = (%d,%d)" % (Qd, (W - 1).kernel().dimension(), (W + 1).kernel().dimension()))
# N=34: invariants m_ij^2/(F_i F_j) under monomial substitutions
F = quartics[34]; vs = (x, y, z)
for i in range(3):
    for j in range(i + 1, 3):
        print("N=34 invariant for pair", (i, j), ":", F.monomial_coefficient(vs[i]^2*vs[j]^2)^2 / (F.monomial_coefficient(vs[i]^4) * F.monomial_coefficient(vs[j]^4)))
