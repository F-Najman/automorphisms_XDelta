# Binary smoothness certificates used for the chart normalisations (p0 != 0, resp. p1 != 0):
# for the binary quartic q(s,t) (restriction of F to a coordinate line), s^5 and t^5 as combinations of q_s, q_t.
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
R.<s,t> = PolynomialRing(QQ)
def cert(q, target):
    qs, qt = q.derivative(s), q.derivative(t)
    mons2 = [s^2, s*t, t^2]; mons5 = [s^(5-i)*t^i for i in range(6)]
    M = matrix(QQ, [[(m*g).monomial_coefficient(mm) for mm in mons5] for g in (qs, qt) for m in mons2])
    v = vector(QQ, [target.monomial_coefficient(mm) for mm in mons5])
    c = M.solve_left(v)
    A = sum(c[i]*mons2[i] for i in range(3)); B = sum(c[3+i]*mons2[i] for i in range(3))
    assert A*qs + B*qt == target
    return A, B
for N, lines in [(34, ["x", "y"]), (43, ["x"]), (45, ["x", "y"])]:
    F = quartics[N]
    for ln in lines:
        q = F(0, s, t) if ln == "x" else F(s, 0, t)
        print("N =", N, " line", ln, "= 0 : q =", q, "  disc =", q(s, 1).univariate_polynomial().discriminant().factor())
        for target in (s^5, t^5):
            A, B = cert(q, target)
            print("    ", target, "= (", A, ")*q_s + (", B, ")*q_t")
