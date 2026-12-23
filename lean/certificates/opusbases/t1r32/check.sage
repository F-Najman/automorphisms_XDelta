# Independent cross-check for Table 1 row 32 (not a Lean premise).
# Run: sage certificates/opusbases/t1r32/check.sage
# Delta = <-1, 44> in (Z/69)^x. The characters of (Z/69)^x trivial on Delta are 1 and
# chi69 = (-3/.)(-23/.). With Sage's own spaces (no eta quotients), T_11 on S_2(Gamma_0(69)) has
# characteristic polynomial (x-4)^3 (x^2+6x+4)^2 and minimal polynomial (x-4)(x^2+6x+4); on
# S_2(69, chi69) it is 0. dim S_2(Gamma_Delta(69)) = 13 = genus. The six minus forms of
# generate.py lie in S_2(69, chi69) and span it, U_3 = T_3 maps W3*F to W1*F, and y_0 = 69a.
G = GammaH(69, [44, 68])
assert G.index() == 192 and G.genus() == 13 and G.dimension_cusp_forms(2) == 13
R.<x> = QQ[]
seen = []
for eps in DirichletGroup(69):
    if eps(44) == 1 and eps(68) == 1:
        S = CuspForms(eps, 2)
        T = S.hecke_matrix(11)
        f, m = T.charpoly(), T.minpoly()
        print("eps(2) =", eps(2), " dim", S.dimension(), " charpoly T11:", f.factor(),
              " minpoly:", m.factor())
        seen.append((ZZ(eps(2)), S.dimension(), R(f.change_ring(QQ)), R(m.change_ring(QQ))))
assert len(seen) == 2
assert (1, 7, (x - 4)^3 * (x^2 + 6*x + 4)^2, (x - 4) * (x^2 + 6*x + 4)) in seen
assert (-1, 6, x^6, x) in seen

# the minus family through q^PREC
PREC = 200
Q.<q> = PowerSeriesRing(ZZ, default_prec=PREC)
def eta_part(d):
    return prod((1 - q^(d*n)) for n in range(1, PREC // d + 2)).add_bigoh(PREC)
W1 = (q * eta_part(1) * eta_part(23)).add_bigoh(PREC)
W3 = W1.V(3).add_bigoh(PREC)
F1 = Q([1] + [6 * sum(kronecker_symbol(-3, d) for d in divisors(n)) for n in range(1, PREC)])
F1 = F1.add_bigoh(PREC)
F23 = F1.V(23).add_bigoh(PREC)
prods = [W1 * F1, W1 * F23, W3 * F1, W3 * F23]
def U3(f):
    return [f[3 * n] for n in range(PREC // 3)]
chi = [e for e in DirichletGroup(69) if e.order() == 2 and e.conductor() == 69][0]
B = CuspForms(chi, 2).q_expansion_basis(PREC)
V = (QQ^PREC).subspace([vector(QQ, [b[n] for n in range(PREC)]) for b in B])
for f in prods:
    assert vector(QQ, [f[n] for n in range(PREC)]) in V
L = PREC // 3
V3 = (QQ^L).subspace([vector(QQ, [b[n] for n in range(L)]) for b in B])
rows = [vector(QQ, [f[n] for n in range(L)]) for f in prods] + [vector(QQ, U3(f)[:L]) for f in prods[:2]]
assert all(r in V3 for r in rows) and matrix(rows).rank() == 6
assert U3(prods[2])[:L] == prods[0].list()[:L] and U3(prods[3])[:L] == prods[1].list()[:L]
# y_0 = 69a
import re
E = EllipticCurve('69a1')
a = E.anlist(300)
assert a[1:8] == [1, 1, 1, -1, 0, 1, -2] and a[11] == 4
text = open("Paper60/OpusBases/X69/Data.lean").read()  # run from lean/
w, v = re.search(r"def jy0 : ℕ → ℤ := \(decode (\d+) (0x[0-9a-f]+)\)", text).groups()
w, v = int(w), int(v, 16)
assert [((v >> (w * n)) % 2^w) - 2^(w - 1) for n in range(301)] == a
print("ok")
