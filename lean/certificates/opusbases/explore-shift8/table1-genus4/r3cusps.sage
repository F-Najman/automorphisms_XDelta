# Row 3 alternative: Z/5 cover X_Delta(25) -> X0(25), branched at the 4 cusps a/5.
PREC=120
R.<q> = PowerSeriesRing(QQ, default_prec=PREC)
def etaq(d): return prod((1-q^(d*n)) for n in range(1,PREC//d+2)).add_bigoh(PREC)
h = (etaq(1)/etaq(25))  # times q^{-1}
t5 = (etaq(1)/etaq(5))^6  # times q^{-1}
# check t5 = h*(h^4+5h^3+15h^2+25h+25) as Laurent series: multiply by q powers
L.<Q> = LaurentSeriesRing(QQ, default_prec=PREC)
H = L(h)*Q^-1; T5 = L(t5)*Q^-1
print("t5 == h^5+5h^4+15h^3+25h^2+25h :", (T5 - (H^5+5*H^4+15*H^3+25*H^2+25*H)).valuation() > 60)
x = polygen(QQ)
f = x^4+5*x^3+15*x^2+25*x+25
Kf.<r> = f.splitting_field()
rts = f.change_ring(Kf).roots(multiplicities=False)
def cr(a,b,c,d): return (a-c)*(b-d)/((a-d)*(b-c))
lam = cr(*rts)
jinv = 256*(lam^2-lam+1)^3/(lam^2*(lam-1)^2)
print("cross-ratio minpoly", lam.minpoly(), " j =", jinv, "(1728 means harmonic)")
