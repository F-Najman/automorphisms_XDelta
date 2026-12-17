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

K12 = CyclotomicField(12)
D13 = DirichletGroup(13, K12); g13 = D13.gens()[0]
G = GammaH(26, [17,25]); H4 = [Integers(26)(h) for h in G._list_of_elements_in_H()]
for A in [[1,11],[5,7],[1,3,9,11],[1,5,7,11],[3,9,1,11]]:
    check(26, H4, K12, [("phi13^%d"%a, g13^a, t) for a in A for t in [1,2]], "row4 family a in %s"%A)
G = GammaH(26, [21,25]); H5 = [Integers(26)(h) for h in G._list_of_elements_in_H()]
for A in [[1,3,5,7,9,11],[1,3,7,9],[1,7],[3,5,9,11],[1,3,5,7]]:
    check(26, H5, K12, [("phi13^%d"%a, g13^a, t) for a in A for t in [1,2]], "row5 family a in %s"%A)
