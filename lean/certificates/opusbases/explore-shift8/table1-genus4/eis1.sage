# weight-one Eisenstein series E1^{psi,phi}(t tau) (TauCeti normalization), products spanning S2(N,chi)
import sys, itertools
rows = {3:(25,[7]),4:(26,[17]),5:(26,[21]),6:(28,[13,15]),7:(28,[19])}
idx = int(sys.argv[1]); PREC = 80
N,gens = rows[idx]
G = GammaH(N, gens+[N-1])
H = [Integers(N)(h) for h in G._list_of_elements_in_H()]
ex = lcm([2] + [Integers(N)(a).multiplicative_order() for a in range(N) if gcd(a,N)==1])
K = CyclotomicField(ex)
DN = DirichletGroup(N, K)
R.<q> = PowerSeriesRing(K, default_prec=PREC)
def B1(chi):
    v = chi.modulus()
    return sum(a*chi(a) for a in range(v))/v
def eis(psi, phi, t):
    u = psi.modulus(); v = phi.modulus()
    c = [K(0)]*PREC
    if u == 1: c[0] = -B1(phi)/2
    if v == 1: c[0] = -B1(psi)/2
    for n in range(1, PREC):
        if n % t: continue
        m = n//t
        c[n] = sum(psi(m//d)*phi(d) for d in divisors(m))
    return R(c, PREC)
series = []
for u in divisors(N):
    for v in divisors(N):
        if N % (u*v): continue
        Du = [c for c in DirichletGroup(u, K) if c.conductor()==u]
        Dv = [c for c in DirichletGroup(v, K) if c.conductor()==v]
        for psi in Du:
            for phi in Dv:
                if psi(-1)*phi(-1) != -1: continue
                if (u,v) > (v,u) and u>1 and v>1: pass
                for t in divisors(N//(u*v)):
                    nb = DN(psi.extend(N) if u>1 else DN(1)) * DN(phi.extend(N) if v>1 else DN(1)) if True else None
                    series.append(((u,psi.values_on_gens(),v,phi.values_on_gens(),t), nb, eis(psi,phi,t)))
print("N", N, "K", K, "# weight-one Eisenstein series (with exchange duplicates)", len(series))
chars = [chi for chi in DN if all(chi(h)==1 for h in H)]
for chi in chars:
    prods = []
    for (l1,n1,f1),(l2,n2,f2) in itertools.combinations_with_replacement(series, 2):
        if n1*n2 == chi:
            prods.append(((l1,l2), f1*f2))
    if not prods:
        print("chi", chi.values_on_gens(), "order", chi.order(), ": no products"); continue
    M = matrix(K, [p.padded_list(PREC) for _,p in prods])
    V = M.row_space()
    Mf = ModularForms(DirichletGroup(N)( [c for c in chi.values_on_gens()] ) if False else chi, 2)
    S = CuspForms(chi, 2)
    Sb = [vector(K, [K(x) for x in f.padded_list(PREC)]) for f in S.q_expansion_basis(PREC)]
    inV = [ (s in V) for s in Sb]
    print("chi", chi.values_on_gens(), "order", chi.order(), "cond", chi.conductor(), ": #products", len(prods), "span dim", V.dimension(), "dim M2", Mf.dimension(), "dim S2", S.dimension(), "S2 basis in span:", inV)
