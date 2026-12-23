# Row 6/7 at N=28: all canonical coordinates are C * (weight-one Eisenstein combination), C=(B1-3B2+2B4)/2
PREC = 200
K.<w> = CyclotomicField(3)
R.<q> = PowerSeriesRing(K, default_prec=PREC)
def B1c(chi):
    v = chi.modulus(); return sum(a*chi(a) for a in range(v))/v
def eis1(phi, t, scale):
    c = [K(0)]*PREC; c[0] = -B1c(phi)/2
    for n in range(1, PREC):
        if n % t: continue
        c[n] = sum(phi(d) for d in divisors(n//t))
    return scale*R(c, PREC)
def ser(f): return R([K(c) for c in f.padded_list(PREC)], PREC)
def eta_prod(r):
    s = sum(d*e for d,e in r.items()); f = R(1)
    for d,e in r.items(): f *= prod((1-q^(d*n)) for n in range(1, PREC//d+2)).add_bigoh(PREC)^e
    return (q^(s//24)*f).add_bigoh(PREC)
D7 = DirichletGroup(7, K); chi = [c for c in D7 if c.order()==6 and c(3)==1+w][0]
E = {(j,t): eis1(chi^j, t, 14) for j in [1,3,5] for t in [1,2,4]}
Bt = {t: eis1(chi^3, t, 2) for t in [1,2,4]}
m4 = [c for c in DirichletGroup(4,K) if c.order()==2][0]
At = {t: eis1(m4, t, 4) for t in [1,7]}
C = (Bt[1] - 3*Bt[2] + 2*Bt[4])/2
print("C =", C.add_bigoh(15))
f14 = eta_prod({1:1,2:1,7:1,14:1}); f14_2 = eta_prod({2:1,4:1,14:1,28:1})
x0 = f14 + f14_2; x1 = f14_2
def quo(f): return (f/C)  # power series division (C = q + ...)
for name,f in [("x0",x0),("x1",x1),("f14",f14),("f14(2t)",f14_2)]:
    h = (f.shift(-1)/C.shift(-1)).add_bigoh(PREC-2)
    M = matrix(K, [Bt[t].padded_list(PREC-2) for t in [1,2,4]])
    try:
        sol = M.solve_left(vector(K, h.padded_list(PREC-2)))
        print(name, "/ C = ", " + ".join("(%s)*B%d"%(c,t) for c,t in zip(sol,[1,2,4])))
    except ValueError:
        print(name, "/C not in span(B1,B2,B4)")
theta = sum(q^(n^2) for n in range(-15,16)).add_bigoh(PREC)
th7 = sum(q^(7*n^2) for n in range(-6,7)).add_bigoh(PREC)
print("A1 == theta^2:", At[1] == theta^2, "; A7 == theta(7t)^2:", At[7]==th7^2)
M = matrix(K, [Bt[t].padded_list(PREC) for t in [1,2,4]])
print("theta*theta7 in span(B):", M.solve_left(vector(K,(theta*th7).padded_list(PREC))))
D28 = DirichletGroup(28, K)
cub = [c for c in D28 if c.order()==3]
chiA = [c for c in cub if c(3)==w][0]; chiB=[c for c in cub if c(3)==w^2][0]
g = ser(CuspForms(chiA,2).q_expansion_basis(PREC)[0]); gb = ser(CuspForms(chiB,2).q_expansion_basis(PREC)[0])
G1 = (E[(5,1)] + 2*(1+w)*E[(5,4)])/14; G2 = (E[(1,1)] - 2*w*E[(1,4)])/14
print("g == C*G1:", g == C*G1, "; gbar == C*G2:", gb == C*G2)
print("G1 =", G1.add_bigoh(8)); print("G2 =", G2.add_bigoh(8))
