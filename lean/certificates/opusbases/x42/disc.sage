# Certificates used in Paper60/OpusBases/X42/Disc.lean. Run with `sage disc.sage`.
# Every identity is rechecked by `linear_combination` in Lean; this script only shows where the
# coefficients come from.
def form(a, b, c):
    return c*(9*a^2 - 9*a*c - b^2)*(-(7*a + c)*(a + c) - b^2)

# no_graph: the coefficients c_i of x^i y^(5-i) in form(x, y, p x + q y) from six evaluations,
# and p, q in the ideal of the c_i.
R.<p,q> = QQ[]
S.<x,y> = R[]
F = form(x, y, p*x + q*y)
cs = [F.monomial_coefficient(x^i*y^(5-i)) for i in range(6)]
pts = [(1,0), (0,1), (1,1), (1,-1), (1,2), (2,1)]
M = matrix(QQ, [[a^i*b^(5-i) for i in range(6)] for (a, b) in pts]).inverse()
for i in range(6):
    print("no_graph c%d =" % i, cs[i], " weights", list(M[i]))
I = R.ideal(cs)
for t in [p, q]:
    L = t.lift(I)
    assert sum(l*c for l, c in zip(L, cs)) == t
    print("no_graph", t, "=", L)

# no_vertical: coefficients of u^1..u^4 in form(β, -α, u) from u = 1, -1, 2, -2.
T.<al,be> = QQ[]
U.<uu> = T[]
Fv = form(be, -al, uu)
cv = [Fv.monomial_coefficient(uu^i) for i in range(1, 5)]
Mv = matrix(QQ, [[t^i for i in range(1, 5)] for t in [1, -1, 2, -2]]).inverse()
for i in range(4):
    print("no_vertical u^%d:" % (i+1), cv[i], " weights", list(Mv[i]))

# block: the coefficient equations of w G(Bt) - k G(t) at c = 1 from the 15-point grid.
R2.<p,q,r,u,s,v,w,k> = QQ[]
S2.<a,b,c> = R2[]
def G(X, Y, Z):
    return (9*X^2 - 9*X*Z - Y^2)*(-7*X^2 - 8*X*Z - Z^2 - Y^2)
E = w*G(p*a + q*b + r*c, u*a + s*b + v*c, w*c) - k*G(a, b, c)
grid = [(i, j) for i in range(5) for j in range(5) if i + j <= 4]
Mg = matrix(QQ, [[ai^i*bj^j for (i, j) in grid] for (ai, bj) in grid]).inverse()
for (i, j) in [(4,0),(3,1),(2,2),(1,3),(0,4),(3,0),(0,3),(2,0),(1,2),(0,0)]:
    wts = Mg.row(grid.index((i, j)))
    coef = E.monomial_coefficient(a^i*b^j*c^(4-i-j))
    assert sum(wts[t]*E(grid[t][0], grid[t][1], 1) for t in range(15)) == coef
    print("E%d%d =" % (i, j), coef, " weights", list(wts))

# binary split: p q (ps - qu)^3 lies in the ideal of the binary equations.
R3.<p,q,u,s> = QQ[]
K = s^4 - 2*q^2*s^2 - 63*q^4
B40 = -63*p^4 - 2*p^2*u^2 + u^4 + 63*K
B31 = 63*p^3*q + p*q*u^2 + p^2*u*s - u^3*s
B22 = -189*p^2*q^2 - q^2*u^2 - 4*p*q*u*s - p^2*s^2 + 3*u^2*s^2 + K
B13 = 63*p*q^3 + q^2*u*s + p*q*s^2 - u*s^3
d = p*s - q*u
L = (p*q*d^3).lift(R3.ideal([B40, B31, B22, B13]))
assert sum(l*e for l, e in zip(L, [B40, B31, B22, B13])) == p*q*d^3
print("pq d^3 =", L)

# Cross-check: the stabilizer computed directly (with z inverting w k det).
R4.<p,q,r,u,s,v,w,k,z> = QQ[]
S4.<a,b,c> = R4[]
E4 = w*G(p*a + q*b + r*c, u*a + s*b + v*c, w*c) - k*G(a, b, c)
gb = R4.ideal([E4.monomial_coefficient(m) for m in E4.monomials()] + [z*w*k*(p*s - q*u) - 1]).groebner_basis()
print("Groebner basis:", gb)
