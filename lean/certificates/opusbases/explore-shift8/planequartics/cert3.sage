# 4-variable version: chart l=(1,al,be), P=(1,p1,p2) (p0 != 0 by smoothness + (II)).
load("macaulay.sage")
R.<al,be,p1,p2> = PolynomialRing(QQ, order='degrevlex')
S.<u,v> = PolynomialRing(R)
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
def system(F, l, w, P):
    grads = [F.derivative(t) for t in (x, y, z)]
    G = sum(P[i] * S(grads[i](*w)) for i in range(3))
    eqI = [G.monomial_coefficient(u^(3-i)*v^i) for i in range(4)]
    gP = [g(*P) for g in grads]
    eqII = [gP[1]*l[2] - gP[2]*l[1], gP[2]*l[0] - gP[0]*l[2], gP[0]*l[1] - gP[1]*l[0]]
    return eqI, eqII
import sys
N = int(sys.argv[1])
F = quartics[N]
# hyperflex / flex info
Hs = matrix(T, 3, 3, lambda i, j: F.derivative((x,y,z)[i]).derivative((x,y,z)[j])).det()
l = (R(1), al, be); w = (-al*u - be*v, u, v); P = (R(1), p1, p2)
eqI, eqII = system(F, l, w, P)
gens = eqI + eqII[1:]
J = R.ideal(gens)
print("N =", N, " 4-var system dim", J.dimension(), " vdim", J.vector_space_dimension())
for Pc in J.minimal_associated_primes():
    print("     comp degree", Pc.vector_space_dimension(), Pc.groebner_basis())
for g in gens: print("    gen:", g)
if J.vector_space_dimension() == 1:
    for target in [al, be, p1, p2]:
        print("   target", target)
        D, co = min_degree_certificate(R, gens, target, 3, 12)
        if co is not None:
            print("     min degree", D, " (terms, cofactor degree, bits) =", cert_size(co))
            if cert_size(co)[0] < 40:
                for c, g in zip(co, gens): print("         cofactor:", c)
        sys.stdout.flush()
