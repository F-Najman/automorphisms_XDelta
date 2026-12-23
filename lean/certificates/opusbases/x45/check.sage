# X_0(45): independent Sage check of the data used by forms.py.
# Run from lean/ with `sage certificates/opusbases/x45/check.sage`.
N = 45; D = [1, 3, 5, 9, 15, 45]; PREC = 80
R.<q> = PowerSeriesRing(QQ, default_prec=PREC)
ETA = [[1, 1, 1, 0, 1, 0], [0, 1, 0, 1, 1, 1], [-1, 1, 2, 2, 1, -1], [-1, 2, 2, -1, 0, 2],
       [2, 0, -1, 2, 2, -1], [2, 1, -1, -1, 1, 2]]
def etaq(r):
    o = sum(d*a for d, a in zip(D, r)); assert o % 24 == 0
    return (q^(o//24) * prod(prod(1 - q^(d*n) for n in range(1, PREC//d + 2))^a
                             for d, a in zip(D, r))).add_bigoh(PREC)
def order(r, c):   # order at a cusp over c in the local parameter (Ligozat)
    return N/gcd(c^2, N) * sum(gcd(d, c)^2 * a / (24*d) for d, a in zip(D, r))
e = [etaq(r) for r in ETA]
B = [f.q_expansion(PREC) for f in CuspForms(Gamma0(N), 2).basis()]
y = [e[0] + 3*e[1], (e[2] - 5*e[3] - e[4] - e[5])/3, e[0] - 3*e[1]]
assert y[0] == B[0] - B[1] + 2*B[2] and y[1] == B[0] + B[1] and y[2] == B[0] - B[1] - 4*B[2]
F = y[0]^4 - 21*y[0]^2*y[1]^2 + 9*y[1]^4 + 7*y[0]^2*y[2]^2 + 3*y[1]^2*y[2]^2 + y[2]^4
assert Gamma0(N).index() == 72 and Gamma0(N).sturm_bound(8) == 48 and F.valuation() >= PREC
assert y[0] + y[2] == 2*e[0]
print("orders of e0..e5 at the cusps over", D)
for r in ETA:
    print("  ", r, [order(r, c) for c in D])
assert [order(ETA[0], c) for c in D] == [3, 1, 3, 1, 1, 1]
mult = [euler_phi(gcd(c, N//c)) for c in D]
assert sum(2 * m for c, m in zip(D, mult) if order(ETA[0], c) == 3) == 4
print("ok: y = [B0-B1+2B2, B0+B1, B0-B1-4B2], F45 = O(q^%d), y0 + y2 = 2 e0, deg poles = 4" % PREC)
