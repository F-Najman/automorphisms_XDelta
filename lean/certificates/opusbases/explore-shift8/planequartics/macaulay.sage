# Minimal-degree ideal-membership certificates via Macaulay matrices (mod p feasibility, then QQ).
import sys, itertools
def monomials_upto(R, D):
    out = []
    for d in range(D + 1):
        out += list(R.monomials_of_degree(d))
    return out
def macaulay_certificate(R, gens, target, D, p=1000003, verbose=True, want_QQ=True):
    """find cofactors c_i (deg(c_i*g_i) <= D) with sum c_i g_i = target. Returns list or None."""
    mons = monomials_upto(R, D)
    idx = {m: i for i, m in enumerate(mons)}
    cols = []   # (gen index, shift monomial)
    entries = {}
    for gi, g in enumerate(gens):
        dg = g.degree()
        if dg > D: continue
        for m in monomials_upto(R, D - dg):
            j = len(cols); cols.append((gi, m))
            for mon, c in zip((m*g).monomials(), (m*g).coefficients()):
                entries[(idx[mon], j)] = c
    Fp = GF(p)
    A = matrix(Fp, len(mons), len(cols), {k: Fp(v) for k, v in entries.items()}, sparse=True)
    b = vector(Fp, len(mons))
    for mon, c in zip(target.monomials(), target.coefficients()):
        b[idx[mon]] = Fp(c)
    try:
        sol = A.solve_right(b)
    except ValueError:
        if verbose: print("      degree", D, ": infeasible mod p (", len(mons), "x", len(cols), ")")
        return None
    if verbose: print("      degree", D, ": feasible mod p (", len(mons), "x", len(cols), ")")
    if not want_QQ:
        return True
    # over QQ: restrict to pivot columns of A (mod p) to get a unique-ish solution
    piv = A.pivots()
    AQ = matrix(QQ, len(mons), len(piv), {(i, piv.index(j)): v for (i, j), v in entries.items() if j in set(piv)}, sparse=True) if False else None
    pivset = {j: k for k, j in enumerate(piv)}
    AQ = matrix(QQ, len(mons), len(piv), {(i, pivset[j]): v for (i, j), v in entries.items() if j in pivset}, sparse=True)
    bQ = vector(QQ, len(mons))
    for mon, c in zip(target.monomials(), target.coefficients()):
        bQ[idx[mon]] = c
    solQ = AQ.solve_right(bQ)
    co = [R(0) for _ in gens]
    for k, j in enumerate(piv):
        if solQ[k] != 0:
            gi, m = cols[j]
            co[gi] += solQ[k] * m
    assert sum(c*g for c, g in zip(co, gens)) == target
    return co
def cert_size(co):
    nt = sum(len(c.monomials()) for c in co)
    bits = max([abs(a.numerator()).nbits() + abs(a.denominator()).nbits() for c in co for a in c.coefficients()] + [0])
    dg = max([c.degree() for c in co if c != 0] + [-1])
    return nt, dg, bits
def min_degree_certificate(R, gens, target, Dmin, Dmax, **kw):
    for D in range(Dmin, Dmax + 1):
        co = macaulay_certificate(R, gens, target, D, **kw)
        if co is not None:
            return D, co
    return None, None
