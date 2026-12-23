# Row 9: weight-two cusp forms on Gamma_Delta(31) as products g*h of weight-one forms.
# g = theta(x^2+xy+8y^2) - theta(2x^2+xy+4y^2) (a weight-one cusp form, nebentypus (./31)),
# h in [g, theta_1, E 7, E 9, E 1, E 3], E j = 62 E_1^{1, phi^j}, phi(3) = zeta_10 = -zeta_5^3.
# Emits Paper60/OpusBases/T1R9/FormsData.lean and RankData.lean.
import os, sys, itertools
here = os.path.dirname(os.path.abspath(sys.argv[0]))
NT = 54            # weight-four Sturm length of Gamma_Delta(31) (index 160)
B = load(os.path.join(here, 'geo_base.sobj')); C = load(os.path.join(here, 'geo_certs.sobj'))
QZ = B['QZ']; pairs = C['pairs']
D = load(os.path.join(here, '..', 'explore-t1', 'data_r9.sobj'))
Mb = D['basis']
K.<z> = CyclotomicField(5)
def z5(x):   # element of Z[zeta5] as (a,b,c,d) in 1, z, z^2, z^3
    x = K(x); l = x.list()   # power basis 1..z^3
    l = l + [0] * (4 - len(l))
    assert all(c in ZZ for c in l), x
    return tuple(ZZ(c) for c in l)
def z5s(x): return "(%d, %d, %d, %d)" % z5(x)
# theta series
def theta(a, b, c, N=NT):
    co = [0] * N
    for x in range(-20, 21):
        for y in range(-20, 21):
            v = a * x * x + b * x * y + c * y * y
            if v < N: co[v] += 1
    return co
th1 = theta(1, 1, 8); th2 = theta(2, 1, 4)
g = [th1[n] - th2[n] for n in range(NT)]
# character
dl = {}; a = 1
for e in range(30):
    dl[a] = e; a = a * 3 % 31
z10 = -z^3
def phi(j, d):
    d = d % 31
    return K(0) if d == 0 else z10 ** (j * dl[d] % 10)
def Ecoef(j, N=NT):
    c0 = -sum(a * phi(j, a) for a in range(1, 31))
    return [c0] + [62 * sum(phi(j, d) for d in divisors(n)) for n in range(1, N)]
E = {j: Ecoef(j) for j in [1, 3, 7, 9]}
H = [[K(c) for c in g], [K(c) for c in th1], E[7], E[9], E[1], E[3]]
def conv(a, b, N=NT): return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(N)]
P = [conv([K(c) for c in g], h) for h in H]
# echelon basis rows of Mb (integral) truncated
X = [[ZZ(Mb[i][n]) for n in range(NT)] for i in range(6)]
# solve X_i = sum_m c_im P_m
PM = matrix(K, [p for p in P])
cmat = []
for i in range(6):
    sol = PM.solve_left(vector(K, X[i]))
    cmat.append(sol)
# common denominators per row
cden = []; cnum = []
for i in range(6):
    den = lcm([c.denominator() for x in cmat[i] for c in K(x).list()])
    cden.append(den); cnum.append([K(den * x) for x in cmat[i]])
print("cden", cden)
# checks
for i in range(6):
    for n in range(NT):
        assert sum(cnum[i][m] * P[m][n] for m in range(6)) == cden[i] * X[i][n]
# quadric checks
jq = {}
for a in range(6):
    for b in range(6):
        jq[(a, b)] = conv(X[a], X[b])
for k in range(6):
    for n in range(NT):
        assert sum(QZ[k][a][b] * jq[(a, b)][n] for a in range(6) for b in range(6)) == 0, (k, n)
print("quadrics hold to", NT)
save({'th1': th1, 'th2': th2, 'g': g, 'E': {j: [z5(c) for c in E[j]] for j in E},
      'P': [[z5(c) for c in p] for p in P], 'X': X, 'cnum': [[z5(c) for c in r] for r in cnum],
      'cden': cden}, os.path.join(here, 'forms.sobj'))
