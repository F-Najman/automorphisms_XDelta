import sys, itertools
rows = {3:(25,[7]),4:(26,[17]),5:(26,[21]),6:(28,[13,15]),7:(28,[19])}
idx = int(sys.argv[1]); PREC = int(sys.argv[2]) if len(sys.argv)>2 else 160
N,gens = rows[idx]
G = GammaH(N, gens+[N-1])
D = DirichletGroup(N)
K = D.base_ring()
H = [Integers(N)(h) for h in G._list_of_elements_in_H()]
chars = [chi for chi in D if all(chi(h)==1 for h in H)]
R.<q> = PowerSeriesRing(K, default_prec=PREC)
forms = []; labels=[]
for chi in chars:
    S = CuspForms(chi, 2)
    B = S.q_expansion_basis(PREC)
    for f in B:
        forms.append(R([K(c) for c in f.padded_list(PREC)], PREC))
        labels.append((chi.order(), chi.values_on_gens()))
print("K =", K, " #forms", len(forms))
for l,f in zip(labels,forms): print(l, f.add_bigoh(12))
def relations(fs, d):
    mons = list(itertools.combinations_with_replacement(range(len(fs)), d))
    rows_ = []
    for m in mons:
        p = prod(fs[i] for i in m)
        rows_.append(p.padded_list(PREC))
    M = matrix(K, rows_)
    ker = M.left_kernel().basis()
    return mons, ker
P = PolynomialRing(K, ['x%d'%i for i in range(len(forms))])
X = P.gens()
for d in [2,3]:
    mons, ker = relations(forms, d)
    print("degree", d, "relations", len(ker))
    for v in ker:
        print("  ", sum(c*prod(X[i] for i in m) for c,m in zip(v,mons)))
