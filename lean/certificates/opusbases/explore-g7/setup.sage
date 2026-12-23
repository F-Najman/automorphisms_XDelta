# Build the canonical model and the modular automorphism group of X_0(N); save to data_N.sobj.
# usage: sage setup.sage N
import sys, os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(here, 'common.sage'))
N = ZZ(sys.argv[1])
idx = N * prod(1 + 1/p for p in prime_divisors(N))
prec = int(4 * idx / 12) + 30
basis = int_basis(N, prec)
g = basis.nrows()
R = PolynomialRing(QQ, ['x%d' % i for i in range(g)])
Q2 = quadrics(basis, R)
print("N", N, "genus", g, "#quadrics", len(Q2), "Hilbert poly", R.ideal(Q2).hilbert_polynomial())
pieces = newform_pieces(N, prec)
print("newform pieces (M, d, dim):", [(P['M'], P['d'], len(P['rows'])) for P in pieces])
ALs = {}
for Q in [d for d in divisors(N) if d > 1 and gcd(d, N // d) == 1]:
    W = al_matrix(N, Q, basis, pieces, prec)
    ok = W*W == 1 and preserves(Q2, W, R)
    print("w_%d: involution & preserves ideal: %s   genus of quotient %d   trace %d" % (Q, ok, (W - 1).right_kernel().dimension(), W.trace()))
    ALs[Q] = W
h = max(h for h in divisors(24) if N % h**2 == 0)
print("h =", h)
F = CyclotomicField(h) if h > 2 else QQ
Sh = shift_matrix(basis, h, F) if h > 1 else None
if Sh is not None:
    RF = R.change_ring(F)
    print("S_%d preserves ideal:" % h, preserves([RF(q) for q in Q2], Sh, RF))
save({'N': N, 'g': g, 'basis': basis, 'quads': [str(q) for q in Q2], 'AL': ALs, 'h': h, 'Sh': Sh},
     os.path.join(here, 'data_%d.sobj' % N))
for q in Q2: print("  ", q)
