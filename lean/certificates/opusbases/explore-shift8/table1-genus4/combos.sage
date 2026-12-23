import itertools
PREC = 150
K.<w> = CyclotomicField(3)
R.<q> = PowerSeriesRing(K, default_prec=PREC)
def B1(chi):
    v = chi.modulus(); return sum(a*chi(a) for a in range(v))/v
def eis1(phi, t, scale):
    c = [K(0)]*PREC; c[0] = -B1(phi)/2
    for n in range(1, PREC):
        if n % t: continue
        c[n] = sum(phi(d) for d in divisors(n//t))
    return scale*R(c, PREC)
def eta_prod(r):
    s = sum(d*e for d,e in r.items()); f = R(1)
    for d,e in r.items(): f *= prod((1-q^(d*n)) for n in range(1, PREC//d+2)).add_bigoh(PREC)^e
    return (q^(s//24)*f).add_bigoh(PREC)
def ser(f): return R([K(c) for c in f.padded_list(PREC)], PREC)
def express(target, prods, name):
    M = matrix(K, [p.padded_list(PREC) for _,p in prods])
    sol = M.solve_left(vector(K, target.padded_list(PREC)))
    # check uniqueness / pick
    terms = [(c, lab) for c,(lab,_) in zip(sol, prods) if c != 0]
    print("  %s ="%name, " + ".join("(%s)*%s"%(c, lab) for c,lab in terms))
# --- Row 6: L21 sextic character mod 7: chi(3) = zeta6 = 1+w
D7 = DirichletGroup(7, K)
chi = [c for c in D7 if c.order()==6 and c(3)==1+w][0]
E = {}
for j in [1,3,5]:
    for t in [1,2,4]:
        E[(j,t)] = eis1(chi^j, t, 14)
print("Row 6: E[j,t] = 14*E1^{1,chi^j}(t tau), chi(3)=1+w (L21 normalization). constant terms:", {j: E[(j,1)][0] for j in [1,3,5]})
x0 = eta_prod({1:1,2:1,7:1,14:1}) + eta_prod({2:1,4:1,14:1,28:1}); x1 = eta_prod({2:1,4:1,14:1,28:1})
D28 = DirichletGroup(28, K)
cub = [c for c in D28 if c.order()==3]
chiA = [c for c in cub if c(3)==w][0]; chiB=[c for c in cub if c(3)==w^2][0]
g = ser(CuspForms(chiA,2).q_expansion_basis(PREC)[0]); gb = ser(CuspForms(chiB,2).q_expansion_basis(PREC)[0])
def prods_for(jsum):
    out=[]
    for (k1,f1),(k2,f2) in itertools.combinations_with_replacement(sorted(E.items()),2):
        if (k1[0]+k2[0]) % 6 == jsum % 6: out.append(("E%d%d*E%d%d"%(k1[0],k1[1],k2[0],k2[1]), f1*f2))
    return out
P0 = prods_for(0); P2 = prods_for(2); P4 = prods_for(4)
print(" #products trivial/chi^2/chi^4:", len(P0), len(P2), len(P4))
# choose a basis subset of products (greedy) then express
def greedy_basis(prods):
    chosen=[]; rows=[]
    for lab,p in prods:
        v = vector(K, p.padded_list(PREC))
        if matrix(K, rows+[v]).rank() > len(rows):
            rows.append(v); chosen.append((lab,p))
    return chosen
for tgt,name,P in [(x0,"x0=f14+f14(2t)",P0),(x1,"x1=f14(2t)",P0),(g,"x2=g (chi^2, g(3)-coef -1-w)",P2),(gb,"x3=gbar",P4)]:
    express(tgt, greedy_basis(P), name)
# --- Row 7 rational family
m4 = [c for c in DirichletGroup(4,K) if c.order()==2][0]; m7 = chi^3
F4 = {t: eis1(m4, t, 4) for t in [1,7]}; F7 = {t: eis1(m7, t, 2) for t in [1,2,4]}
print("Row 7: A_t = 4*E1^{1,chi_-4}(t tau) (t=1,7): A_1 =", F4[1].add_bigoh(8), "; B_t = 2*E1^{1,chi_-7}(t tau) (t=1,2,4): B_1 =", F7[1].add_bigoh(8))
chi28 = [c for c in D28 if c.order()==2 and c.conductor()==28][0]
y2, y3 = [ser(b) for b in CuspForms(chi28,2).q_expansion_basis(PREC)]
P28 = [("A%d*B%d"%(s,t), F4[s]*F7[t]) for s in [1,7] for t in [1,2,4]]
X = y2 - y3; Y = y2 + 3*y3
express(X, P28, "X=x2-x3"); express(Y, P28, "Y=x2+3x3")
Ptriv = [("A%d*A%d"%(s,u), F4[s]*F4[u]) for s,u in [(1,1),(1,7),(7,7)]] + [("B%d*B%d"%(s,u), F7[s]*F7[u]) for s,u in [(1,1),(1,2),(1,4),(2,2),(2,4),(4,4)]]
W = x0 + x1; Zc = x0 - 3*x1
express(W, greedy_basis(Ptriv), "W=x0+x1"); express(Zc, greedy_basis(Ptriv), "Z=x0-3x1")
