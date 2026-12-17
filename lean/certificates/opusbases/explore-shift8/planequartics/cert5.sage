# P-only formulation: l = grad F(P) (polar line), condition: polar cubic of P vanishes on the polar line.
# chart p0 = 1, L0 = F_x(P) != 0.   usage: sage cert5.sage N
load("macaulay.sage")
import sys
N = int(sys.argv[1])
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
F = quartics[N]
R = PolynomialRing(QQ, 'p1,p2', order='degrevlex'); p1, p2 = R.gens()
S.<u,v> = PolynomialRing(R)
P = (R(1), p1, p2)
grads = [F.derivative(t) for t in (x, y, z)]
L = [R(g(*P)) for g in grads]
w = (-L[1]*u - L[2]*v, L[0]*u, L[0]*v)
G = sum(P[i] * S(grads[i](*w)) for i in range(3))
gens = [G.monomial_coefficient(u^(3-i)*v^i) for i in range(4)]
print("degrees:", [g.degree() for g in gens], " terms:", [len(g.monomials()) for g in gens])
print("gcd of gens:", gcd(gens).factor())
J = R.ideal(gens)
print("dim J:", J.dimension())
for Pc in J.minimal_associated_primes():
    print("   comp:", Pc.groebner_basis(), " L0 in comp:", L[0] in Pc)
Js = J.saturation(R.ideal(L[0]))[0]
print("saturation by L0:", Js.groebner_basis())
# divide out common factor if any
g0 = gcd(gens)
gens2 = [g // g0 for g in gens]
J2 = R.ideal(gens2)
print("after removing gcd: dim", J2.dimension(), " degrees", [g.degree() for g in gens2])
if J2.dimension() == 0:
    print("  vdim", J2.vector_space_dimension())
    for Pc in J2.minimal_associated_primes():
        print("   comp:", Pc.groebner_basis(), " L0 in comp:", L[0] in Pc)
    for k in range(0, 4):
        for target in [p1 * L[0]^k, p2 * L[0]^k]:
            if target in J2:
                D, co = min_degree_certificate(R, gens2, target, target.degree(), 40, verbose=False)
                print("  k =", k, " target", "p1*L0^k" if target == p1*L[0]^k else "p2*L0^k", " min degree", D, " size", cert_size(co) if co else None)
            else:
                print("  k =", k, " target not in ideal")
