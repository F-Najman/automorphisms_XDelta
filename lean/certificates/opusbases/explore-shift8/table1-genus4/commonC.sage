# Do the N=26 canonical forms share a weight-one factor C (as at level 28)?
PREC = 60
K = CyclotomicField(12); z = K.gen()
R.<q> = PowerSeriesRing(K, default_prec=PREC)
def B1c(chi):
    v = chi.modulus(); return sum(a*chi(a) for a in range(v))/v
def eis1(phi, t):
    c = [K(0)]*PREC; c[0] = -B1c(phi)/2
    for n in range(1, PREC):
        if n % t: continue
        c[n] = sum(phi(d) for d in divisors(n//t))
    return R(c, PREC)
def ser(f): return R([K(c) for c in f.padded_list(PREC)], PREC)
D13 = DirichletGroup(13, K); g13 = D13.gens()[0]
odd = [a for a in range(12) if (g13^a)(-1) == -1]
D26 = DirichletGroup(26, K)
targets = {}
targets['S2(26)'] = [ser(f) for f in CuspForms(Gamma0(26),2).q_expansion_basis(PREC)]
for c in D26:
    if c.order() in [2,3]:
        targets['chi order %d, c(7)=%s'%(c.order(), c(7))] = [ser(f) for f in CuspForms(c,2).q_expansion_basis(PREC)]
for a in odd:
    phi = g13^a
    S.<x,y> = PolynomialRing(K)
    Cser = [eis1(phi,1), eis1(phi,2)]
    # for each target f and candidate C = x*E1 + y*E2 (projective), check f/C in span of weight-one Eisenstein with char = char(f)*phibar
    res = {}
    for name, fl in targets.items():
        for f in fl:
            # char of f
            pass
    # Simple test: C must divide every cusp form; find C with C | x0 for S2(26) basis: solve x0 = C*Y with Y in span E1^{1,phibar}(t)
    Yb = [eis1(phi^-1,1), eis1(phi^-1,2)]
    T.<a1,a2,b1,b2> = PolynomialRing(K)
    f = targets['S2(26)'][0]
    eqs = [sum((a1 if i==0 else a2)*(b1 if j==0 else b2)*(Cser[i]*Yb[j])[n] for i in range(2) for j in range(2)) - f[n] for n in range(25)]
    I = T.ideal(eqs)
    print("phi = g^%d (order %d): x0 = C*Y solvable?"%(a, phi.order()), I.dimension() >= 0, I.dimension())
