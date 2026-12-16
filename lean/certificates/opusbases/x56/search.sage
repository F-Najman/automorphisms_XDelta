# How the level-56 data were chosen (exploratory; Lean checks everything it uses).
# 1. Weight-two eta quotients on Γ₀(56) with trivial character and positive order at all cusps.
# 2. The basis y = (56a, 56b, f(τ)+f(2τ), 4f(4τ)+f(2τ), f(2τ)), f = 14a, adapted to the modular
#    group ⟨w₇⟩ × ⟨w₈, τ ↦ τ + 1/2⟩, and its expression in five of the eta quotients.
# 3. The three quadrics through the canonical model.
import itertools
N = 56; D = divisors(N); PREC = 60
R.<q> = PowerSeriesRing(QQ, default_prec=PREC)
def ligozat(r, c):
    return N*sum(gcd(c, d)^2*r[d]/(gcd(c, N//c)*c*d) for d in D)/24
cands = []
for vals in itertools.product(range(-4, 5), repeat=len(D)):
    if sum(vals) != 4: continue
    r = dict(zip(D, vals))
    if sum(d*r[d] for d in D) % 24 or sum((N//d)*r[d] for d in D) % 24: continue
    if not prod(QQ(d)^r[d] for d in D).is_square(): continue
    ords = [ligozat(r, c) for c in D]
    if min(ords) > 0: cands.append((vals, ords))
print(len(cands), "eta quotients")
def etaq(vals):
    r = dict(zip(D, vals)); e = sum(d*r[d] for d in D)//24
    s = R(1)
    for d in D:
        s *= prod((1 - q^(d*n)) for n in range(1, PREC//d + 1)).add_bigoh(PREC)^r[d]
    return (q^e*s).add_bigoh(PREC)
E = [etaq(v) for v, _ in cands]
nf = Newforms(56, names='a')
F = R(Newforms(14, names='a')[0].q_expansion(PREC))
def sub(f, d): return R(sum(f[n]*q^(d*n) for n in range(PREC//d + 1))).add_bigoh(PREC)
Y = [R(nf[0].q_expansion(PREC)), R(nf[1].q_expansion(PREC)), F + sub(F, 2), 4*sub(F, 4) + sub(F, 2), sub(F, 2)]
basis = [2, 3, 4, 6, 7]
for i in basis: print("e", basis.index(i), cands[i])
M = matrix(QQ, [[E[i][n] for n in range(PREC)] for i in basis])
print(matrix(QQ, [M.solve_left(vector(QQ, [y[n] for n in range(PREC)])) for y in Y]))
mons = [(i, j) for i in range(5) for j in range(i, 5)]
P = matrix(QQ, [[(Y[i]*Y[j])[n] for n in range(PREC)] for (i, j) in mons])
print("rank of the products", P.rank())
for row in P.left_kernel().basis_matrix().echelon_form():
    print({mons[k]: row[k] for k in range(15) if row[k]})
