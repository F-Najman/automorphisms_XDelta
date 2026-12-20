# Modular automorphism group M of X_0(120) acting on S_2(Gamma_0(120)).
# usage: sage grp.sage   -> grp.log (printed), grp_mats.sobj
import itertools, os, sys
N = 120
S = CuspForms(Gamma0(N), 2)
g = S.dimension()
prec = 200
B = S.q_expansion_basis(prec)
Mq = matrix(QQ, [[f[n] for n in range(1, prec)] for f in B])
# matrices acting on row vectors of coefficients in basis B
def mat_from_images(imgs):
    # imgs: list of q-expansion coefficient vectors (n=1..prec-1) of images of B[i]
    X = Mq.solve_left(matrix(QQ, imgs))
    assert X * Mq == matrix(QQ, imgs)
    return X
# AL operators via Sage (on the basis of S)
W = {}
for d in [3, 5, 8]:
    A = S.atkin_lehner_operator(d).matrix()
    W[d] = A
    print("W_%d^2 == 1:" % d, A^2 == 1)
# translation tau -> tau + 1/2: a_n -> (-1)^n a_n
T2 = mat_from_images([[(-1)^n * f[n] for n in range(1, prec)] for f in B])
print("T2^2 == 1:", T2^2 == 1)
# check the AL matrices are expressed in the same basis as q_expansion_basis
# (S.atkin_lehner_operator acts w.r.t. S.basis(); q_expansion_basis is S.basis() q-exps)
gens = {'w3': W[3], 'w5': W[5], 'w8': W[8], 's2': T2}
G = MatrixGroup([m.change_ring(QQ) for m in gens.values()])
print("order M =", G.order())
P = G.as_permutation_group()
print("IdGroup:", P.group_id(), P.structure_description())
els = list(G)
names = {}
# words: express elements as products
from itertools import product
labels = list(gens.keys())
mats = {k: matrix(QQ, v) for k, v in gens.items()}
# BFS for short words
I = identity_matrix(QQ, g)
seen = {I.__repr__(): ''}
frontier = [(I, '')]
words = [(I, '1')]
key = lambda m: tuple(m.list())
seenk = {key(I): '1'}
while frontier:
    nf = []
    for m, w in frontier:
        for k in labels:
            mm = m * mats[k]
            kk = key(mm)
            if kk not in seenk:
                ww = (w + '*' + k) if w else k
                seenk[kk] = ww
                nf.append((mm, ww))
    frontier = nf
print("BFS elements:", len(seenk))
elts = [(matrix(QQ, g, g, list(k)), w) for k, w in seenk.items()]
def order(m):
    o = 1; x = m
    while x != I:
        x = x * m; o += 1
    return o
print("element, order, trace, centralizes s2?, central?")
for m, w in elts:
    o = order(m)
    tr = m.trace()
    cen = all(m * e == e * m for e, _ in elts)
    cs2 = (m * T2 == T2 * m)
    line = "%-22s ord %d tr %3s  comm_s2 %s central %s" % (w, o, tr, cs2, cen)
    if o == 2:
        h = (g + tr) / 2
        r = 2 * g + 2 - 4 * h
        line += "  quot genus %s fixed pts %s" % (h, r)
    print(line)
save({'gens': gens, 'basis_prec': prec}, 'grp_mats.sobj')
