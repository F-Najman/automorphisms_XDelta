# Block stabilisers: B in GL2 with q2 o B = q2 and q4 o B = q4 (exactly), for F = x^4 + x^2 q2(y,z) + q4(y,z).
load("macaulay.sage")
R.<a,b,c,d> = PolynomialRing(QQ, order='degrevlex')
S.<y,z> = PolynomialRing(R)
def block_system(q2, q4):
    Y = a*y + b*z; Z = c*y + d*z
    e2 = q2(Y, Z) - q2(y, z); e4 = q4(Y, Z) - q4(y, z)
    return [e2.monomial_coefficient(m) for m in (y^2, y*z, z^2)] + [e4.monomial_coefficient(y^(4-i)*z^i) for i in range(5)]
cases = {
  "N=43 (y=x1,z=x2), stabiliser of e1": (2*y^2 + 8*y*z + 16*z^2, -3*y^4 + 8*y^3*z + 16*y^2*z^2 + 48*y*z^3 + 64*z^4),
  "N=43 rescaled z=2*x2": (2*y^2 + 4*y*z + 4*z^2, -3*y^4 + 4*y^3*z + 4*y^2*z^2 + 6*y*z^3 + 4*z^4),
  "N=43 (Y=x1+2x2, Z=2x2)": (2*y^2 + 2*z^2, -3*y^4 + 16*y^3*z - 26*y^2*z^2 + 22*y*z^3 - 5*z^4),
  "N=45 stabiliser of e2 (y:=x0, z:=x2; F/9 = x1^4 + ...)": ((-21*y^2 + 3*z^2)/9, (y^4 + 7*y^2*z^2 + z^4)/9),
  "N=45 stabiliser of e3 (y:=x0, z:=x1)": (7*y^2 + 3*z^2, y^4 - 21*y^2*z^2 + 9*z^4),
  "N=45 stabiliser of e1 (y:=x1, z:=x2)": (-21*y^2 + 7*z^2, 9*y^4 + 3*y^2*z^2 + z^4),
  "N=34 stabiliser of e1 (F -> -F; y:=x1, z:=x2)": (6*y^2 + 8*z^2, -8*y^4 - 6*y^2*z^2 - z^4),
}
for name, (q2, q4) in cases.items():
    gens = block_system(q2, q4)
    J = R.ideal(gens)
    print("===", name); print("   q2 =", q2, "  q4 =", q4)
    print("   dim", J.dimension(), " vdim J", J.vector_space_dimension(), " vdim rad J", J.radical().vector_space_dimension())
    for Pc in J.minimal_associated_primes():
        print("     comp degree", Pc.vector_space_dimension(), Pc.groebner_basis())
    if J.vector_space_dimension() == 2:
        for target in [b, c, a - d]:
            D, co = min_degree_certificate(R, gens, target, 2, 12, verbose=False)
            print("   target", target, ": min degree", D, " (terms, cofactor degree, bits) =", cert_size(co))
            if cert_size(co)[0] <= 25:
                for cc, g in zip(co, gens): print("         cofactor:", cc, "   * [", g, "]")
            with open("certs/blocks.txt", "a") as fh:
                fh.write("# %s\n# B = [[a,b],[c,d]], (y,z) -> (a*y+b*z, c*y+d*z); q2 = %s; q4 = %s\n# IDENTITY: target = sum_i cofactor_i * gen_i\n# target: %s   size %s, total degree %d\n" % (name, q2, q4, target, cert_size(co), D))
                for i, (cc, g) in enumerate(zip(co, gens)): fh.write("gen%d: %s\ncofactor%d: %s\n" % (i, g, i, cc))
                fh.write("\n")
    elif J.vector_space_dimension() == 4:
        for target in [b, c]:
            if target in J:
                D, co = min_degree_certificate(R, gens, target, 2, 12, verbose=False)
                print("   target", target, ": min degree", D, " (terms, cofactor degree, bits) =", cert_size(co))
                if cert_size(co)[0] <= 25:
                    for cc, g in zip(co, gens): print("         cofactor:", cc, "   * [", g, "]")
                with open("certs/blocks.txt", "a") as fh:
                    fh.write("# %s\n# B = [[a,b],[c,d]], (y,z) -> (a*y+b*z, c*y+d*z); q2 = %s; q4 = %s\n# IDENTITY: target = sum_i cofactor_i * gen_i\n# target: %s   size %s, total degree %d\n" % (name, q2, q4, target, cert_size(co), D))
                    for i, (cc, g) in enumerate(zip(co, gens)): fh.write("gen%d: %s\ncofactor%d: %s\n" % (i, g, i, cc))
                    fh.write("\n")
            else:
                print("   target", target, "not in ideal")
