# Write the quadrics of data_N.sobj as Magma code: quads_N.m defines g and Quads(F).
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
for N in [80, 84, 98, 100]:
    D = load(os.path.join(here, 'data_%d.sobj' % N))
    g = D['g']
    names = ",".join("x%d" % i for i in range(g))
    with open(os.path.join(here, 'quads_%d.m' % N), 'w') as f:
        f.write("g := %d;\nfunction Quads(F)\n  P<%s> := PolynomialRing(F, %d);\n  return P, [\n" % (g, names, g))
        f.write(",\n".join("    %s" % q.replace(' ', '') for q in D['quads']))
        f.write("\n  ];\nend function;\n")
