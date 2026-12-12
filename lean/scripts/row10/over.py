from sage.all import *
import sys
from grp import build
row = int(sys.argv[1])
N, Delta, gens, elts, words, perms = load("G_row%d.sobj" % row)
elts2, words2, perms2, proj_norm, in_Gamma, idx = build(N, Delta, gens)
tab = load("tab_row%d.sobj" % row)
def perm_of(M):
    return [idx(proj_norm(M*E))+1 for E in elts]
# cone generators: pick one matrix per key
cone = []
for key in sorted(tab):
    if row == 10 and key == ('par', 2, 7): continue   # square of the order 4 cusp generator
    if row == 17 and key == ('ell', 2, 13): continue
    X = tab[key][0][0]
    cone.append((key, X.list(), perm_of(X)))
    print(key, X.list())

import subprocess
hdr = 'G := Group(%s);\n' % ",".join("PermList(%s)" % p for p in perms)
hdr += 'cone := [%s];\n' % ",".join("PermList(%s)" % c[2] for c in cone)
body = open('over_body.g').read()
runs = ""
for n, sig in [(64, [2,4,8]), (96, [2,3,12]), (96, [2,4,6]), (96, [3,3,4]), (160, [2,4,5]), (192, [2,3,8])]:
    runs += 'r_%d_%s := RunOrder(%d, %s);;\n' % (n, "".join(map(str,sig)), n, sig)
open('over_row%d.g' % row, 'w').write(hdr + body + runs + 'QUIT;\n')
