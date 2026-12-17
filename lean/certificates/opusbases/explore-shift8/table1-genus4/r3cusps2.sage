PREC=200
L.<q> = LaurentSeriesRing(QQ, default_prec=PREC)
def etaq(d): return prod((1-q^(d*n)) for n in range(1,PREC//d+2)).add_bigoh(PREC)
t = q^-1*etaq(1)/etaq(25)
j = L(j_invariant_qexp(PREC))
quart = t^4+5*t^3+15*t^2+25*t+25
G = (j*t^25*quart).add_bigoh(PREC-60)
# reduce G by powers of t: G should equal a polynomial in t of degree 30
coeffs = {}
rem = G
for k in range(30, -1, -1):
    c = rem[-k]
    coeffs[k] = c
    rem = rem - c*t^k
print("remainder valuation (should be large):", rem.valuation(), " poly in t:", sum(coeffs[k]*polygen(QQ,'T')^k for k in coeffs).factor())
