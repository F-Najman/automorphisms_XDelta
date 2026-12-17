R.<al,be,p0,p1,p2> = PolynomialRing(QQ, order='degrevlex')
S.<u,v> = PolynomialRing(R)
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
def system(F, l, w):
    grads = [F.derivative(t) for t in (x, y, z)]
    P = (p0, p1, p2)
    G = sum(P[i] * S(grads[i](*w)) for i in range(3))
    eqI = [G.monomial_coefficient(u^(3-i)*v^i) for i in range(4)]
    gP = [g(p0, p1, p2) for g in grads]
    eqII = [gP[1]*l[2] - gP[2]*l[1], gP[2]*l[0] - gP[0]*l[2], gP[0]*l[1] - gP[1]*l[0]]
    eqN = [sum(l[i]*P[i] for i in range(3)) - 1]
    return eqI, eqII, eqN
for N in [34, 43, 45]:
    F = quartics[N]
    l = (R(1), al, be); w = (-al*u - be*v, u, v)
    eqI, eqII, eqN = system(F, l, w)
    J = R.ideal(eqI + eqN)
    print(N, "chart1: (I)+(N) only: dim", J.dimension(), " vdim", J.vector_space_dimension() if J.dimension() == 0 else None)
    for Pc in J.minimal_associated_primes():
        print("     comp degree", Pc.vector_space_dimension(), Pc.groebner_basis()[:2])
    # which spurious solutions have l(P) = 0 ?
    J0 = R.ideal(eqI + [al*p1 + be*p2 + p0]).saturation(R.ideal([p0,p1,p2]))[0]
    print("    solutions with l(P)=0 (projective in P): dim", J0.dimension())
