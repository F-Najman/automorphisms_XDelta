from sage.all import *
import sys
from grp import build
row = int(sys.argv[1])
N, Delta, gens, elts, words, perms = load("G_row%d.sobj" % row)
elts2, words2, perms2, proj_norm, in_Gamma, idx = build(N, Delta, gens)
data = load("fix_row%d.sobj" % row)
G = libgap.Group([libgap.PermList(p) for p in perms])
print("G id", G.IdGroup(), G.StructureDescription())
cc = G.ConjugacyClasses()
print("classes:", [(i, c.Representative().Order(), c.Size()) for i, c in enumerate(cc)])
def perm_of(M):
    return libgap.PermList([idx(proj_norm(M*E))+1 for E in elts])
def cls(p):
    for i, c in enumerate(cc):
        if p in c: return i
Z = G.Center(); print("center", Z.IdGroup(), "derived", G.DerivedSubgroup().IdGroup(), "frattini", G.FrattiniSubgroup().IdGroup())
tab = {}
for k, v in data.items():
    for (X, z) in v:
        p = perm_of(X)
        key = (k[0], int(p.Order()), cls(p))
        tab.setdefault(key, []).append((X, z))
for key in sorted(tab):
    v = tab[key]
    v.sort(key=lambda xz: max(abs(e) for e in xz[0].list()))
    print(key, len(v), [(xz[0].list(), xz[1]) for xz in v[:4]])
save({k: [(x, str(z)) for x, z in v[:50]] for k, v in tab.items()}, "tab_row%d.sobj" % row)
