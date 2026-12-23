# The modular group M = Gamma0(30)+ / ±Gamma1(30) as permutations of the 32 cusps of X1(30),
# and the images of elliptic elements of order two (the branch data of X1(30) -> X1(30)/M).
N = 30
G1 = Gamma1(N)
cusps = G1.cusps()
assert len(cusps) == 32
def idx(c):
    for i, d in enumerate(cusps):
        if G1.are_equivalent(c, d): return i
    raise ValueError
def act(g, c):
    a, b, cc, d = g
    p, q = c.numerator(), c.denominator()
    return Cusp(a*p + b*q, cc*p + d*q)
def perm(g):
    return [idx(act(g, c)) + 1 for c in cusps]
def al(q):
    # Atkin-Lehner matrix [[q x, y],[N z, q w]] of determinant q
    for x in range(1, 50):
        for z in range(-20, 21):
            # q*x*q*w - y*N*z = q  ->  q*x*w - y*(N/q)*z = 1
            r = N // q
            g = gcd(q*x, r*z)
            if g != 1: continue
            _, w, yy = xgcd(q*x, r*z)  # w*q*x + yy*r*z = 1
            y = -yy
            assert q*x*w - y*r*z == 1
            return (q*x, y, N*z, q*w)
gens = {}
for d in [7, 11, 13]:
    # diamond: matrix in Gamma0(30) with lower right entry = d mod 30
    for c in range(30, 3000, 30):
        g, a, b = xgcd(d, c)
        if g == 1:
            # a*d + b*c = 1 ; matrix [[a, -b],[c, d]] has det a d + b c = 1
            gens['dia%d' % d] = (a, -b, c, d); break
for q in [2, 3, 5]:
    gens['W%d' % q] = al(q)
perms = {k: perm(v) for k, v in gens.items()}
# elliptic elements of order two: [[d x, y],[N z, -d x]], det d  <=> d x^2 + (N/d) y z = -1
ell = {}
for d in [2, 3, 5, 6, 10, 15, 30]:
    r = N // d
    found = []
    for x in range(-6, 7):
        for z in range(-12, 13):
            if z == 0: continue
            num = -1 - d*x*x
            if num % (r*z) != 0: continue
            y = num // (r*z)
            g = (d*x, y, N*z, -d*x)
            # content of the binary quadratic form of the fixed point
            disc_cont = gcd([N*z, 2*d*x, y]) if False else None
            found.append((g, gcd([N*z, d*x, y])))
    ell[d] = found
out = open('mgroup.data', 'w')
out.write('gens := rec(\n' + ',\n'.join('%s := PermList(%s)' % (k, v) for k, v in perms.items()) + ');\n')
out.write('ell := [\n')
rows = []
for d, lst in ell.items():
    for g, cont in lst:
        rows.append('[%d, %d, PermList(%s)]' % (d, cont, perm(g)))
out.write(',\n'.join(rows) + '];\n')
out.close()
print({d: len(v) for d, v in ell.items()})
