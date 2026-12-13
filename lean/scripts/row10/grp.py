# Compute G = Nor(Gamma_Delta(N))/Gamma_Delta(N) for rows 10 (N=32) and 17 (N=40)
from sage.all import *
import itertools, sys

def setup(N, Delta, gens):
    """gens: list of (name, integer 2x2 matrix M with positive det); element of PSL2(R) is M/sqrt(det)."""
    Delta = set(d % N for d in Delta)
    def proj_norm(M):
        # normalize integer matrix up to scalar: primitive, sign
        g = gcd(M.list())
        M = M / g
        for x in M.list():
            if x != 0:
                if x < 0: M = -M
                break
        M = matrix(ZZ, M); M.set_immutable()
        return M
    def in_Gamma(M):
        # M integer matrix, primitive; in Gamma*(scalars)?
        M = proj_norm(M)
        if M.det() != 1: return False
        a,b,c,d = M.list()
        return c % N == 0 and (d % N in Delta)
    return proj_norm, in_Gamma

def build(N, Delta, gens):
    proj_norm, in_Gamma = setup(N, Delta, gens)
    def same(A, B):
        return in_Gamma(A.adjugate()*B)
    I = proj_norm(identity_matrix(ZZ,2))
    elts = [I]
    words = [()]
    frontier = [0]
    gm = [proj_norm(matrix(ZZ, g)) for (_, g) in gens]
    while frontier:
        new = []
        for i in frontier:
            for gi, g in enumerate(gm):
                X = proj_norm(elts[i]*g)
                if not any(same(E, X) for E in elts):
                    elts.append(X); words.append(words[i]+(gi,)); new.append(len(elts)-1)
        frontier = new
        if len(elts) > 500: raise RuntimeError("too many")
    n = len(elts)
    def idx(X):
        for j,E in enumerate(elts):
            if same(E, X): return j
        raise RuntimeError
    # left regular: g acts on coset elts[i] Gamma by  g*elts[i]
    perms = []
    for g in gm:
        perms.append([idx(proj_norm(g*E))+1 for E in elts])
    return elts, words, perms, proj_norm, in_Gamma, idx

if __name__ == "__main__":
    row = int(sys.argv[1])
    if row == 10:
        N = 32; Delta = [1,15,17,31]
        # scaled by 2 where needed
        gens = [("t", [[2,1],[0,2]]), ("u", [[1,0],[16,1]]), ("d", [[5,2],[32,13]]), ("w", [[0,-1],[32,0]])]
    else:
        N = 40; Delta = [1,9,21,29,31,39,11,19]
        # Nor = D^-1 Gamma0(10)+ D, D = diag(2,1): (a b; c d) -> (a b/2; 2c d)
        def cj(M):
            a,b,c,d = M
            return [[2*a, b],[4*c, 2*d]]
        gens = [("t", cj([1,1,0,1])), ("u", cj([1,0,10,1])), ("w2", cj([2,1,10,6])), ("w5", cj([5,2,10,5])), ("w10", cj([0,-1,10,0])),
                ("d", [[3,1],[80,27]])]
    elts, words, perms, proj_norm, in_Gamma, idx = build(N, Delta, gens)
    print(len(elts))
    # check normalizing on generators of Gamma
    G = GammaH(N, [d for d in Delta])
    ok = True
    for g in G.generators():
        gg = matrix(ZZ, 2, 2, list(g))
        for (_, m) in gens:
            m = matrix(ZZ, m)
            if not in_Gamma(m*gg*m.adjugate()) or not in_Gamma(m.adjugate()*gg*m): ok = False
    print("normalizes:", ok)
    P = PermutationGroup([Permutation(p) for p in perms])
    print(P.order(), P.structure_description(), P.group_id())
    save((N, Delta, gens, elts, words, perms), "G_row%d.sobj" % row)
