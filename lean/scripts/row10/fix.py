from sage.all import *
import sys, itertools, random
from grp import build
row = int(sys.argv[1])
N, Delta, gens, elts, words, perms = load("G_row%d.sobj" % row)
elts2, words2, perms2, proj_norm, in_Gamma, idx = build(N, Delta, gens)
assert [list(e) for e in elts2] == [list(e) for e in elts]
gm = [proj_norm(matrix(ZZ, g)) for (_, g) in gens]
names = [g[0] for g in gens]
P = PermutationGroup([Permutation(p) for p in perms])
Pg = P.gens()
def perm_of(M):
    # left mult permutation of M on cosets
    return P(Permutation([idx(proj_norm(M*E))+1 for E in elts]))
# random words; find elliptic / parabolic elements
random.seed(1)
found = {}
allg = gm + [proj_norm(g.adjugate()) for g in gm]
def classify(M):
    tr = M.trace(); dt = M.det()
    if tr*tr < 4*dt: return "ell"
    if tr*tr == 4*dt: return "par"
    return "hyp"
seen = set()
frontier = [proj_norm(identity_matrix(ZZ,2))]
seen.add(frontier[0])
res = []
for L in range(1, 8):
    new = []
    for M in frontier:
        for g in allg:
            X = proj_norm(M*g)
            if X in seen: continue
            seen.add(X); new.append(X)
            c = classify(X)
            if c != "hyp":
                res.append((c, X))
    frontier = new
    print(L, len(seen), len(res), flush=True)
    if len(seen) > 60000: break
# fixed points
def fixpt(M):
    a,b,c,d = M.list()
    if classify(M) == "par":
        if c == 0: return "oo"
        return QQ(a-d)/(2*c)
    K = QQbar
    disc = (a+d)**2 - 4*(a*d-b*c)
    z = (K(a-d) + K(disc).sqrt())/(2*c)
    if z.imag() < 0: z = z.conjugate()
    return z
data = {}
for c, X in res:
    p = perm_of(X)
    if p.is_one(): continue
    key = (c, str(fixpt(X)) if c=="par" else (X[1,0]*X[1,0]/X.det(), ), p)
    z = fixpt(X)
    data.setdefault((c, p.order(), str(P.conjugacy_class(p).representative())), []).append((X, z))
for k, v in data.items():
    print(k, len(v), [ (list(x[0]), x[1]) for x in v[:3]])
save(data, "fix_row%d.sobj" % row)
