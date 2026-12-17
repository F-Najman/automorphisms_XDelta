# Is the row-6 cusp form g (or gbar) a product of two weight-one forms from the Eisenstein spaces?
PREC = 60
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
def ser(f): return R([K(c) for c in f.padded_list(PREC)], PREC)
D7 = DirichletGroup(7, K); chi = [c for c in D7 if c.order()==6 and c(3)==1+w][0]
E = {(j,t): eis1(chi^j, t, 14) for j in [1,3,5] for t in [1,2,4]}
D28 = DirichletGroup(28, K)
cub = [c for c in D28 if c.order()==3]
chiA = [c for c in cub if c(3)==w][0]; chiB=[c for c in cub if c(3)==w^2][0]
g = ser(CuspForms(chiA,2).q_expansion_basis(PREC)[0]); gb = ser(CuspForms(chiB,2).q_expansion_basis(PREC)[0])
S.<a1,a2,a4,b2,b4> = PolynomialRing(K)  # normalize b1 = 1 (or try b-leading variants)
ts = [1,2,4]
for tgt,name,pairs in [(g,"g",[(1,1),(3,5)]),(gb,"gbar",[(5,5),(1,3)])]:
    for (j1,j2) in pairs:
        for bnorm in range(3):
            bv = [None,None,None]; free = [b2,b4]
            bvars = []
            idx = 0
            for i in range(3):
                if i == bnorm: bv[i] = S(1)
                else: bv[i] = free[idx]; idx+=1
            A = [a1,a2,a4]
            prodser = [[E[(j1,ts[i])]*E[(j2,ts[k])] for k in range(3)] for i in range(3)]
            eqs = []
            for n in range(0, 30):
                eqs.append(sum(A[i]*bv[k]*prodser[i][k][n] for i in range(3) for k in range(3)) - tgt[n])
            I = S.ideal(eqs)
            V = I.variety() if I.dimension()==0 else ("dim", I.dimension())
            if V and V != [] :
                print(name, "= (sum a_t E%d,t)(sum b_t E%d,t) with b_%d=1:"%(j1,j2,ts[bnorm]), V)
