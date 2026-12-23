# General chart-by-chart homology certificates.
# usage: sage cert4.sage N perm chart
#   perm: a permutation of 012 applied to the variables of F (which variable plays the role of x), e.g. 012, 102, 210
#   chart: 1 -> l=(1,al,be), P=(1,p1,p2)  [vars al,be,p1,p2]
#          2 -> l=(0,1,be),  P=(p0,1,p2)  [vars be,p0,p2]     (use when F is even in the 2nd variable)
#          2n-> l=(0,1,be),  P=(p0,1-be*p2,p2) [vars be,p0,p2] (normalisation l(P)=1, no parity needed)
#          3 -> l=(0,0,1),   P=(p0,p1,1)  [vars p0,p1]
load("macaulay.sage")
import sys
N = int(sys.argv[1]); perm = [int(c) for c in sys.argv[2]]; chart = sys.argv[3]
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
 430: x^4 + 2*x^2*(y^2+z^2) - 3*y^4 + 16*y^3*z - 26*y^2*z^2 + 22*y*z^3 - 5*z^4,
 431: x^4 + x^2*(2*y^2+4*y*z+4*z^2) - 3*y^4 + 4*y^3*z + 4*y^2*z^2 + 6*y*z^3 + 4*z^4,
}
F0 = quartics[N]
vars0 = (x, y, z)
F = F0(*[vars0[perm.index(i)] for i in range(3)])   # new variable k = old variable perm[k]
print("N =", N, "perm", perm, "chart", chart, " F =", F)
if chart == '1':
    R = PolynomialRing(QQ, 'al,be,p1,p2', order='degrevlex'); al, be, p1, p2 = R.gens()
    S.<u,v> = PolynomialRing(R)
    l = (R(1), al, be); w = (-al*u - be*v, u, v); P = (R(1), p1, p2); pv = [p1, p2]
elif chart == '2':
    R = PolynomialRing(QQ, 'be,p0,p2', order='degrevlex'); be, p0, p2 = R.gens()
    S.<u,v> = PolynomialRing(R)
    l = (R(0), R(1), be); w = (u, -be*v, v); P = (p0, R(1), p2); pv = [p0, p2]
elif chart == '2n':
    R = PolynomialRing(QQ, 'be,p0,p2', order='degrevlex'); be, p0, p2 = R.gens()
    S.<u,v> = PolynomialRing(R)
    l = (R(0), R(1), be); w = (u, -be*v, v); P = (p0, 1 - be*p2, p2); pv = [p0, p2]
elif chart == '3':
    R = PolynomialRing(QQ, 'p0,p1', order='degrevlex'); p0, p1 = R.gens()
    S.<u,v> = PolynomialRing(R)
    l = (R(0), R(0), R(1)); w = (u, v, S(0)); P = (p0, p1, R(1)); pv = [p0, p1]
grads = [F.derivative(t) for t in (x, y, z)]
G = sum(P[i] * S(grads[i](*w)) for i in range(3))
eqI = [G.monomial_coefficient(u^(3-i)*v^i) for i in range(4)]
gP = [R(g(*P)) for g in grads]
eqII = [gP[1]*l[2] - gP[2]*l[1], gP[2]*l[0] - gP[0]*l[2], gP[0]*l[1] - gP[1]*l[0]]
gens = [g for g in eqI + eqII if g != 0]
# drop a redundant (II) equation: keep those not implied (simple heuristic: remove exact duplicates)
J = R.ideal(gens)
if J.dimension() == -1 or R(1) in J:
    print("  unit ideal"); targets = [R(1)]
else:
    print("  dim", J.dimension(), " vdim J", J.vector_space_dimension(), " vdim rad J", J.radical().vector_space_dimension())
    for Pc in J.minimal_associated_primes():
        print("     comp degree", Pc.vector_space_dimension(), Pc.groebner_basis())
    Jp = J.elimination_ideal([g for g in R.gens() if g not in pv])
    targets = list(Jp.groebner_basis())
    print("  elimination ideal in", pv, ":", targets)
for g in gens: print("    gen (deg %d, %d terms):" % (g.degree(), len(g.monomials())), g)
for target in targets:
    print("   target", target); sys.stdout.flush()
    D, co = min_degree_certificate(R, gens, target, max(3, target.degree()), 14)
    if co is not None:
        print("     min degree", D, " (terms, cofactor degree, bits) =", cert_size(co))
        if cert_size(co)[0] <= 30:
            for c, g in zip(co, gens): print("         cofactor:", c)
        with open("certs/N%d_perm%s_chart%s.txt" % (N, sys.argv[2], chart), "a") as fh:
            fh.write("# N=%d perm=%s chart=%s ring QQ[%s]\n# F = %s\n# l = %s, P = %s\n# IDENTITY: target = sum_i cofactor_i * gen_i   (verified exactly over QQ)\n# target: %s\n# size (cofactor terms, max cofactor degree, max coefficient bits) = %s, total degree %d\n" % (N, sys.argv[2], chart, ",".join(str(g) for g in R.gens()), F, l, P, target, cert_size(co), D))
            for i, (c, g) in enumerate(zip(co, gens)):
                fh.write("gen%d: %s\ncofactor%d: %s\n" % (i, g, i, c))
            fh.write("\n")
    sys.stdout.flush()
