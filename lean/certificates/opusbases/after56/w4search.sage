# How the data of w4model.py and w6octic.py were found (exploration; Lean checks everything it uses).
# Usage: sage certificates/opusbases/after56/w4search.sage N   (N in 26, 50, 39)
# For the echelon basis f, g, h of S₂(Γ₀(N)) it checks that the degree-two function x is the
# weight-zero eta quotient DELTA, that y² is the packet polynomial in x, and that for the chosen
# cusp eta quotients A = x·B and U = y·B^(e+1)/A^e is the recorded combination.
import itertools, sys
N = int(sys.argv[1]); PREC = 160
CFG = {26: dict(k=4, e=1, delta=(-2, 2, 2, -2), A=(-1, 5, 5, -1), B=(1, 3, 3, 1),
                U=[((-1, 3, 5, 1), 13), ((1, 5, 3, -1), -1)], F=[1, -8, 8, -18, 8, -8, 1]),
       50: dict(k=4, e=1, delta=(-1, 1, 0, 0, 1, -1), A=(-2, 5, 0, 4, 2, -1), B=(-1, 4, 0, 4, 1, 0),
                U=[((-2, 4, 0, 4, 2, 0), 5), ((-1, 5, 0, 4, 1, -1), -1)], F=[1, -4, 0, -10, 0, -4, 1]),
       39: dict(k=6, e=2, delta=(-1, 1, 1, -1), A=(2, 4, 4, 2), B=(3, 3, 3, 3),
                U=[((2, 2, 4, 4), 13), ((4, 4, 2, 2), -1)], F=[1, -6, 3, 12, -23, 12, 3, -6, 1])}
c = CFG[N]
R.<q> = PowerSeriesRing(QQ, default_prec=PREC)
L.<Q> = LaurentSeriesRing(QQ, default_prec=PREC)
Bs = [R(f) for f in CuspForms(Gamma0(N), 2).q_expansion_basis(PREC)]
D = divisors(N)
def etaq(vals):
    r = dict(zip(D, vals)); e = sum(d*r[d] for d in D)//24
    s = R(1)
    for d in D:
        s *= R(prod((1 - q^(d*n)) for n in range(1, PREC//d + 1))).add_bigoh(PREC)^r[d]
    return L(q^e*s.add_bigoh(PREC)) if e >= 0 else L(s)*Q^e
f, g = L(Bs[0]), L(Bs[1])
def D_(h): return Q*h.derivative()
if c['e'] == 1:
    x = f/g; W = f*D_(g) - g*D_(f); y = -W/g^3   # the sign is irrelevant for y²
else:
    x = (f + g)/g; y = D_(x)/L(Bs[2])
print("x is the eta quotient", c['delta'], ":", (x - etaq(c['delta'])).valuation() >= PREC - 10)
F = c['F']
print("y^2 = F(x):", (y^2 - sum(F[i]*x^i for i in range(len(F)))).valuation() >= PREC - 30)
A, B = etaq(c['A']), etaq(c['B'])
print("A = x B:", (A - x*B).valuation() >= PREC - 10)
U = y*B^(c['e'] + 1)/A^c['e']
Ut = sum(a*etaq(v) for v, a in c['U'])
print("U = recorded combination:", (U - Ut).valuation() >= PREC - 30)
