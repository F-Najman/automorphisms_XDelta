rows = [(25,[7]),(26,[17]),(26,[21]),(28,[13,15]),(28,[19])]
for N,gens in rows:
    G = GammaH(N, gens+[N-1])
    print(N, gens, "index", G.index(), "genus", G.genus(), "ncusps", G.ncusps(), "e2,e3", G.nu2(), G.nu3())
    D = DirichletGroup(N)
    H = [Integers(N)(h) for h in G._list_of_elements_in_H()]
    chars = [chi for chi in D if all(chi(h)==1 for h in H)]
    for chi in chars:
        S = CuspForms(chi, 2)
        print("   chi order", chi.order(), "conductor", chi.conductor(), "values on gens", chi.values_on_gens(), "dim S2", S.dimension(), "new", S.new_submodule().dimension())
