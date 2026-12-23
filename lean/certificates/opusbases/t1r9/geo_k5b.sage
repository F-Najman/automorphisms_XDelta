# Row 9: K-data (continuation of geo_k5.sage, chart t1 = 1, w = t0).
import os, sys, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
B = load(os.path.join(here, 'geo_base.sobj')); C = load(os.path.join(here, 'geo_certs.sobj'))
QZ = B['QZ']; AZ = B['AZ']; NZ = C['NZ']; g = 6
P.<X> = QQ[]
f = X^5 + X^4 - 12*X^3 - 21*X^2 + X + 5
K.<e> = NumberField(f)
S4.<t0, t1, t2, t3> = QQ[]
tt = [t0, t1, t2, t3]
Wt = sum(tt[l] * NZ[l].change_ring(S4) for l in range(4))
def pf4(M, rows):
    a, b, c, d = rows
    return M[a][b] * M[c][d] - M[a][c] * M[b][d] + M[a][d] * M[b][c]
pfq = [pf4(Wt, [i for i in range(5) if i != j]) for j in range(5)]
I = S4.ideal(pfq)
# homogenized elimination elements (chart t1), with cofactors
h2 = 5 * t2 * t1^3 + (10 * t0^4 + 32 * t0^3 * t1 - 11 * t0^2 * t1^2 - 96 * t0 * t1^3 - 60 * t1^4)
h3 = 5 * t3 * t1^3 - (20 * t0^4 + 69 * t0^3 * t1 - 21 * t0^2 * t1^2 - 228 * t0 * t1^3 - 135 * t1^4)
hu = 5 * t0^5 + 21 * t0^4 * t1 + 8 * t0^3 * t1^2 - 59 * t0^2 * t1^3 - 75 * t0 * t1^4 - 25 * t1^5
cof = {}
for name, el in [('h2', h2), ('h3', h3), ('hu', hu)]:
    assert el in I, name
    cof[name] = el.lift(I)
# zero case: t1 = 0 => t = 0
zc = {}
J = I + S4.ideal([t1])
for a in [0, 2, 3]:
    for n in range(1, 6):
        if tt[a] ** n in J:
            zc[a] = (n, (tt[a] ** n).lift(J)); break
print("zero case exps", {a: zc[a][0] for a in zc})
# roots
U = hu.subs({t1: 1}).univariate_polynomial()
rts = [r for r, _ in U.change_ring(K).roots()]
assert len(rts) == 5
pts = []
for r in rts:
    p = [r, K(1), -(10 * r^4 + 32 * r^3 - 11 * r^2 - 96 * r - 60) / 5, (20 * r^4 + 69 * r^3 - 21 * r^2 - 228 * r - 135) / 5]
    assert all(q(*p) == 0 for q in pfq)
    pts.append(p)
def den(z): return lcm([c.denominator() for c in z.list()])
print("point denominators", [[den(z) for z in p] for p in pts])
save({'pfq': pfq, 'cof': cof, 'zc': zc, 'rts': rts, 'pts': pts, 'h2': h2, 'h3': h3, 'hu': hu}, os.path.join(here, 'geo_k5.sobj'))
