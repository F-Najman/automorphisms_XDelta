# Moebius stabilisers of root sets: over CC (numerically, 200 bits) and over F_p (exactly).
import itertools
def mobius_from_triples(K, src, dst):
    # matrix M in GL2(K) with M.(src_i) = dst_i (finite points only)
    def to_std(a, b, c):   # matrix sending a,b,c -> 0,1,oo :  t -> (t-a)(b-c)/((t-c)(b-a))
        return matrix(K, [[b - c, -a*(b - c)], [b - a, -c*(b - a)]])
    return to_std(*dst).inverse() * to_std(*src) if False else to_std(*dst).adjugate() * to_std(*src)
def act(M, t):
    num = M[0,0]*t + M[0,1]; den = M[1,0]*t + M[1,1]
    return None if den == 0 else num/den
def stab_modp(f, p, blocks=None):
    """number of elements of PGL2(F_p) permuting the roots of f (all in F_p, distinct); blocks: list of polys whose root sets must each be preserved"""
    K = GF(p)
    rts = [r for r, e in f.change_ring(K).roots()]
    assert len(rts) == f.degree() and f.change_ring(K).discriminant() != 0
    S = set(rts)
    bl = None
    if blocks:
        bl = [set(r for r, e in g.change_ring(K).roots()) for g in blocks]
    cnt = 0; elts = []
    src = rts[:3]
    for dst in itertools.permutations(rts, int(3)):
        M = mobius_from_triples(K, src, dst)
        if M.det() == 0: continue
        im = [act(M, r) for r in rts]
        if None in im or set(im) != S: continue
        if bl is not None and any(set(act(M, r) for r in b) != b for b in bl): continue
        cnt += 1; elts.append(M)
    return cnt
def stab_CC(f, blocks=None, prec=300, tol=1e-40):
    K = ComplexField(prec)
    rts = [r for r, e in f.change_ring(K).roots()]
    def idx(z):
        for i, r in enumerate(rts):
            if abs(z - r) < tol: return i
        return None
    bl = None
    if blocks:
        bl = [set(idx(r) for r, e in g.change_ring(K).roots()) for g in blocks]
    out = []
    src = rts[:3]
    for dst in itertools.permutations(rts, int(3)):
        M = mobius_from_triples(K, src, dst)
        ok = True; perm = []
        for r in rts:
            den = M[1,0]*r + M[1,1]
            if abs(den) < tol: ok = False; break
            j = idx((M[0,0]*r + M[0,1]) / den)
            if j is None: ok = False; break
            perm.append(j)
        if not ok or sorted(perm) != list(range(len(rts))): continue
        if bl is not None and any(set(perm[i] for i in b) != b for b in bl): continue
        out.append(perm)
    return out
def brute_modp(f, p):
    """full brute force over PGL2(F_p): count matrices (up to scalar) permuting the root set"""
    K = GF(p); rts = [r for r, e in f.change_ring(K).roots()]; S = set(rts); cnt = 0
    for a, b, c, d in itertools.product(K, repeat=int(4)):
        if a*d - b*c == 0: continue
        # normalise: first nonzero of (a,b,c,d) is 1
        first = next(t for t in (a, b, c, d) if t != 0)
        if first != 1: continue
        ok = True
        for r in rts:
            den = c*r + d
            if den == 0 or (a*r + b)/den not in S: ok = False; break
        if ok: cnt += 1
    return cnt
def splitting_primes(f, bound, start=5):
    out = []
    for p in primes(start, bound):
        g = f.change_ring(GF(p))
        if g.degree() == f.degree() and g.discriminant() != 0 and len(g.roots()) == f.degree():
            out.append(p)
    return out
T.<t> = PolynomialRing(QQ)
print("=== N = 57: sextic P = t^6 + t^4 + 43 t^2 + 19 (t = v/u on the conic C2)")
P57 = t^6 + t^4 + 43*t^2 + 19
print("  irreducible:", P57.is_irreducible(), " disc:", P57.discriminant().factor())
st = stab_CC(P57); print("  stabiliser over CC: order", len(st), st)
pr = splitting_primes(P57, 3000); print("  primes < 3000 with complete splitting:", pr)
for p in pr[:8]:
    print("    p =", p, " roots:", sorted(r for r, e in P57.change_ring(GF(p)).roots()), " stabiliser order mod p:", stab_modp(P57, p), (" brute force: %d" % brute_modp(P57, p)) if p < 80 else "")
print("=== N = 43: P = (W^2+2W+2)(W^4+3W^3+4W^2+8W-12),  W = 4*x2/x1")
q2 = t^2 + 2*t + 2; q4 = t^4 + 3*t^3 + 4*t^2 + 8*t - 12
P43 = q2*q4
print("  factorisation:", P43.factor(), " disc:", P43.discriminant().factor())
st = stab_CC(P43); print("  stabiliser of the 6-point set over CC: order", len(st), st)
st = stab_CC(P43, blocks=[q2, q4]); print("  stabiliser preserving roots(q2) and roots(q4) over CC: order", len(st))
st = stab_CC(q4); print("  stabiliser of roots(q4) alone over CC: order", len(st))
pr = splitting_primes(P43, 6000); print("  primes < 6000 with complete splitting:", pr)
for p in pr[:8]:
    print("    p =", p, " roots:", sorted(r for r, e in P43.change_ring(GF(p)).roots()), " stabiliser order mod p:", stab_modp(P43, p), " (blocks:", stab_modp(P43, p, blocks=[q2, q4]), ")")
