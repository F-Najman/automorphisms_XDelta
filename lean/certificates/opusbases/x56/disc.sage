# Certificates used in Paper60/OpusBases/X56/Disc.lean. Run with `sage disc.sage`.
# Lean rechecks every identity by `linear_combination`; this script shows where they come from.
def Qf(a, b, c):
    return 4*a^2 + 8*b^2 + 8*c^2 - 11*a*b - 11*a*c + 12*b*c
def form(a, b, c):
    return a*b*c*Qf(a, b, c)

# det of the net
R0.<s0,s1,s2> = QQ[]
H1 = diagonal_matrix(QQ, [1,-1,0,0,4])
H2 = matrix(QQ, [[0,0,0,0,0],[0,1,0,0,-1],[0,0,-1,1,0],[0,0,1,-1,0],[0,-1,0,0,-7]])
H3 = matrix(QQ, [[0,0,0,0,0],[0,1,0,0,1],[0,0,-1,-1,0],[0,0,-1,-1,0],[0,1,0,0,-7]])
assert (s0*H1 + s1*H2 + s2*H3).det() == -4*form(s0, s1, s2)

# no_graph: coefficients of form(x, y, p x + q y) from evaluations; p, q in the ideal
R.<p,q> = QQ[]
S.<x,y> = R[]
F = form(x, y, p*x + q*y)
deg = 5
cs = [F.monomial_coefficient(x^i*y^(deg-i)) for i in range(deg+1)]
pts = [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1)]
M = matrix(QQ, [[a^i*b^(deg-i) for i in range(deg+1)] for (a, b) in pts]).inverse()
I = R.ideal(cs)
print("no_graph radical", I.radical().gens())
for t in [p, q]:
    for e in range(1, 6):
        if t^e in I:
            L = (t^e).lift(I)
            assert sum(l*c for l, c in zip(L, cs)) == t^e
            used = [i for i in range(deg+1) if L[i] != 0]
            print("no_graph", t, "^", e, "=", {i: L[i] for i in used})
            for i in used:
                print("   c%d =" % i, cs[i], "weights", list(M[i]))
            break

# no_vertical: u^3 coefficient of form(β, -α, u)
T.<al,be> = QQ[]
U.<uu> = T[]
Fv = form(be, -al, uu)
print("no_vertical coeffs", [Fv.monomial_coefficient(uu^i) for i in range(5)])
Mv = matrix(QQ, [[t^i for i in range(1, 5)] for t in [1, -1, 2, -2]]).inverse()
print("no_vertical u^3 weights", list(Mv[2]))

# permutation cases: (B s)_j = mu_j s_{σ(j)}
P.<X,Y,Z,k> = QQ[]
V.<a,b,c> = P[]
grid = [(1,1,1),(1,1,2),(1,2,1),(2,1,1),(1,2,3),(1,-1,1)]
mons = [a^2, b^2, c^2, a*b, a*c, b*c]
for sig in [(0,1,2),(0,2,1),(1,0,2),(2,1,0),(1,2,0),(2,0,1)]:
    s = [a, b, c]
    Fx = form(X*s[sig[0]], Y*s[sig[1]], Z*s[sig[2]]) - k*form(a, b, c)
    G = Fx // (a*b*c)
    assert G*a*b*c == Fx
    Mg = matrix(QQ, [[m(a=pa, b=pb, c=pc) for m in mons] for (pa, pb, pc) in grid]).inverse()
    coef = [G.monomial_coefficient(m) for m in mons]
    print("sigma", sig)
    for i in range(6):
        w = [Mg[i][t]/(grid[t][0]*grid[t][1]*grid[t][2]) for t in range(6)]
        assert sum(w[t]*Fx(a=grid[t][0], b=grid[t][1], c=grid[t][2]) for t in range(6)) == coef[i]
        print("  coef", mons[i], "=", coef[i], " weights", w)
    J = P.ideal(coef)
    if sig in [(0,1,2),(0,2,1)]:
        for tgt in [X*(X - Y)*k, X*(X - Z)*k]:
            for e in range(1, 4):
                if (tgt*k^(e-1)) in J:
                    print("  target", tgt*k^(e-1), "=", (tgt*k^(e-1)).lift(J)); break
    else:
        for e in range(1, 6):
            if k^e in J:
                print("  k^%d =" % e, (k^e).lift(J)); break
