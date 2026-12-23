# restricted families of weight-one Eisenstein series E1^{1,phi}(t tau); check that products span S2(N,chi)
import sys, itertools
PREC = 100
def B1(chi):
    v = chi.modulus(); return sum(a*chi(a) for a in range(v))/v
def eis1(R, K, phi, t):
    # E1^{1,phi}(t tau), constant -B_{1,phi}/2, coefficients sum_{d|m} phi(d)
    c = [K(0)]*PREC
    c[0] = -B1(phi)/2
    for n in range(1, PREC):
        if n % t: continue
        m = n//t
        c[n] = sum(phi(d) for d in divisors(m))
    return R(c, PREC)
def check(N, H, K, fam, label):
    R = PowerSeriesRing(K, 'q', default_prec=PREC)
    DN = DirichletGroup(N, K)
    ser = [((lab, t), DN(phi.extend(N)) if phi.modulus()!=N else DN(phi), eis1(R, K, phi, t)) for lab,phi,t in fam]
    chars = [chi for chi in DN if all(chi(h)==1 for h in H)]
    print("==", label, "N", N, "#series", len(ser))
    for chi in chars:
        prods = [((l1,l2), f1*f2) for (l1,n1,f1),(l2,n2,f2) in itertools.combinations_with_replacement(ser,2) if n1*n2==chi]
        S = CuspForms(chi, 2)
        if not prods:
            print("  chi", chi.values_on_gens(), "dimS2", S.dimension(), "NO products"); continue
        M = matrix(K, [p.padded_list(PREC) for _,p in prods]); V = M.row_space()
        Sb = [vector(K, [K(x) for x in f.padded_list(PREC)]) for f in S.q_expansion_basis(PREC)]
        print("  chi", chi.values_on_gens(), "order", chi.order(), "dimM2", ModularForms(chi,2).dimension(), "dimS2", S.dimension(), "#prods", len(prods), "span", V.dimension(), "S2 in span:", all(s in V for s in Sb))
# Row 6: sextic char mod 7, j odd, t in {1,2,4}
K6 = CyclotomicField(6)
D7 = DirichletGroup(7, K6); chi7 = [c for c in D7 if c.order()==6][0]
G = GammaH(28, [13,15,27]); H6 = [Integers(28)(h) for h in G._list_of_elements_in_H()]
check(28, H6, K6, [(("chi7^%d"%j), chi7^j, t) for j in [1,3,5] for t in [1,2,4]], "row6 sextic-mod-7 family")
check(28, H6, K6, [(("chi7^%d"%j), chi7^j, t) for j in [1,5] for t in [1,2,4]], "row6 sextic-mod-7 family, j in {1,5}")
# Row 7: chi_{-4} (t in 1,7) and chi_{-7} (t in 1,2,4), rational
G = GammaH(28, [19,27]); H7 = [Integers(28)(h) for h in G._list_of_elements_in_H()]
m4 = [c for c in DirichletGroup(4, K6) if c.order()==2][0]
m7 = chi7^3
check(28, H7, K6, [("chi-4", m4, t) for t in [1,7]] + [("chi-7", m7, t) for t in [1,2,4]], "row7 rational family")
# Row 4: quartic chars mod 13, t in {1,2}
K12 = CyclotomicField(12)
D13 = DirichletGroup(13, K12); g13 = D13.gens()[0]  # order 12
G = GammaH(26, [17,25]); H4 = [Integers(26)(h) for h in G._list_of_elements_in_H()]
check(26, H4, K12, [("phi13^%d"%a, g13^a, t) for a in [3,9] for t in [1,2]], "row4 quartic-mod-13 family")
G = GammaH(26, [21,25]); H5 = [Integers(26)(h) for h in G._list_of_elements_in_H()]
check(26, H5, K12, [("phi13^%d"%a, g13^a, t) for a in [1,3,5,7,9,11] for t in [1,2]], "row5 odd-mod-13 family")
check(26, H5, K12, [("phi13^%d"%a, g13^a, t) for a in [1,3,9,11] for t in [1,2]], "row5 family a in {1,3,9,11}")
# Row 3: odd chars mod 25 of order 20 (t=1), order 4 mod 5 (t in 1,5)
K20 = CyclotomicField(20)
D25 = DirichletGroup(25, K20); g25 = D25.gens()[0]
D5 = DirichletGroup(5, K20); g5 = D5.gens()[0]
G = GammaH(25, [7,24]); H3 = [Integers(25)(h) for h in G._list_of_elements_in_H()]
check(25, H3, K20, [("eps25^%d"%a, g25^a, 1) for a in range(20) if (g25^a).order()==20] + [("eps5^%d"%a, g5^a, t) for a in [1,3] for t in [1,5]], "row3 family")
