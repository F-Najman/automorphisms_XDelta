# Independent cross-check for Table 1 row 19 (not a Lean premise).
# Run: sage certificates/opusbases/t1r19/check.sage
# The characters of (Z/44)^x trivial on Delta = <-1, 7> are 1 and (44/.). With Sage's own modular
# symbols (no eta quotients), T_3 on S_2(Gamma_0(44)) has characteristic polynomial (x-1)(x+1)^3
# and on S_2(44, (44/.)) it has (x^2+3)^2; dim S_2(Gamma_Delta(44)) = 8 = genus.
G = GammaH(44, [7, 43])
assert G.index() == 144 and G.genus() == 8 and G.dimension_cusp_forms(2) == 8
R.<x> = QQ[]
seen = []
for eps in DirichletGroup(44):
    if eps(7) == 1 and eps(43) == 1:
        S = CuspForms(eps, 2)
        f = S.hecke_matrix(3).charpoly()
        print("eps(3) =", eps(3), " dim", S.dimension(), " charpoly T3:", f.factor())
        seen.append((ZZ(eps(3)), S.dimension(), R(f.change_ring(QQ))))
assert len(seen) == 2
assert (1, 4, (x - 1) * (x + 1)^3) in seen and (-1, 4, (x^2 + 3)^2) in seen
print("ok")
