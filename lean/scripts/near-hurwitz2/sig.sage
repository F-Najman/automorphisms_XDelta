rows = {6:(28,[13,15],36),10:(32,[17,31],32),16:(40,[39,21],64),17:(40,[9,21,31],32),20:(45,[34,44],48),27:(54,[35],108),37:(96,[43,95],128)}
for r,(N,gens,M) in rows.items():
    G = GammaH(N, gens)
    print(r, N, "genus", G.genus(), "ncusps", G.ncusps(), "nu2", G.nu2(), "nu3", G.nu3(), "index", G.index(), "widths", sorted(G.cusp_width(c) for c in G.cusps()))
