# Sparsified certificates: greedy deletion of shift columns (mod p), then exact solve over QQ.
# usage: sage sparse.sage N [D] [seed]     (chart 1, l=(1,al,be), P=(1,p1,p2); targets = generators of the elimination ideal in p1,p2)
load("macaulay.sage")
import sys, random
N = int(sys.argv[1]); D = int(sys.argv[2]) if len(sys.argv) > 2 else 7; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
F = quartics[N]
R = PolynomialRing(QQ, 'al,be,p1,p2', order='degrevlex'); al, be, p1, p2 = R.gens()
S.<u,v> = PolynomialRing(R)
l = (R(1), al, be); w = (-al*u - be*v, u, v); P = (R(1), p1, p2)
grads = [F.derivative(t) for t in (x, y, z)]
G = sum(P[i] * S(grads[i](*w)) for i in range(3))
eqI = [G.monomial_coefficient(u^(3-i)*v^i) for i in range(4)]
gP = [R(g(*P)) for g in grads]
eqII = [gP[1]*l[2] - gP[2]*l[1], gP[2]*l[0] - gP[0]*l[2], gP[0]*l[1] - gP[1]*l[0]]
gens = eqI + eqII
J = R.ideal(gens)
targets = list(J.elimination_ideal([al, be]).groebner_basis())
def sparse_certificate(R, gens, target, D, p=1000003, seed=1):
    mons = monomials_upto(R, D); idx = {m: i for i, m in enumerate(mons)}
    cols = []; entries = {}
    for gi, g in enumerate(gens):
        if g.degree() > D: continue
        for m in monomials_upto(R, D - g.degree()):
            j = len(cols); cols.append((gi, m))
            for mon, c in zip((m*g).monomials(), (m*g).coefficients()):
                entries[(idx[mon], j)] = c
    Fp = GF(p)
    A = matrix(Fp, len(mons), len(cols), {k: Fp(vv) for k, vv in entries.items()})
    b = vector(Fp, len(mons))
    for mon, c in zip(target.monomials(), target.coefficients()): b[idx[mon]] = Fp(c)
    Ab = A.augment(b.column())
    def feasible(act):
        sub = Ab.matrix_from_columns(act + [len(cols)])
        return sub.rank() == A.matrix_from_columns(act).rank()
    act = list(range(len(cols)))
    if not feasible(act): return None
    rnd = random.Random(int(seed))
    order = list(range(len(cols)))
    # delete high-degree shifts of long generators first, with random tie-breaking
    order.sort(key=lambda j: (-(cols[j][1].degree()), -len(gens[cols[j][0]].monomials()), rnd.random()))
    for j in order:
        trial = [t for t in act if t != j]
        if feasible(trial): act = trial
    AQ = matrix(QQ, len(mons), len(act), {(i, act.index(j)): vv for (i, j), vv in entries.items() if j in set(act)})
    bQ = vector(QQ, len(mons))
    for mon, c in zip(target.monomials(), target.coefficients()): bQ[idx[mon]] = c
    sol = AQ.solve_right(bQ)
    co = [R(0) for _ in gens]
    for k, j in enumerate(act):
        gi, m = cols[j]; co[gi] += sol[k] * m
    assert sum(c*g for c, g in zip(co, gens)) == target
    return co
for target in targets:
    co = sparse_certificate(R, gens, target, D, seed=seed)
    if co is None: print("N =", N, "target", target, ": infeasible at degree", D); continue
    print("N =", N, " target", target, " degree", D, ": (cofactor terms, cofactor degree, bits) =", cert_size(co), "  expanded product terms:", sum(len(c.monomials())*len(g.monomials()) for c, g in zip(co, gens)))
    sys.stdout.flush()
    with open("cert_N%d_%s_D%d.txt" % (N, str(target).replace("*", "").replace("^", "").replace(" ", "").replace("/", "over"), D), "w") as fh:
        fh.write("# N=%d chart l=(1,al,be), P=(1,p1,p2); identity: target = sum cofactor_i * gen_i\n# target: %s\n" % (N, target))
        for i, (c, g) in enumerate(zip(co, gens)):
            fh.write("gen%d: %s\ncofactor%d: %s\n" % (i, g, i, c))
