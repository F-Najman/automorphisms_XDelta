# Discovery and cross-check for Paper60/Row40Hecke/Minus*.lean (not a Lean premise).
# Run: sage certificates/row40hecke/minus_forms.sage
K.<I> = CyclotomicField(4)
G = DirichletGroup(40, K)
Delta = [1, 19, 21, 39]
for c in G:
    if all(c(d) == 1 for d in Delta):
        print("order", c.order(), "conductor", c.conductor(), "chi(9) =", c(9),
              "dim S2(40, chi) =", CuspForms(c, 2).dimension())
# The quartic spaces (chi(9) = -1) are 2-dimensional each, with T7 = 0.
PREC = 80
R.<q> = PowerSeriesRing(K, default_prec=PREC)
G5 = DirichletGroup(5, K); G8 = DirichletGroup(8, K); G1 = DirichletGroup(1, K)
kappa40 = [c for c in G if c.order() == 2 and c.conductor() == 40 and c(-1) == -1][0]
kappa8 = [c for c in G8 if c.order() == 2 and c.conductor() == 8 and c(-1) == 1][0]
psi5 = [c for c in G5 if c.order() == 4 and c(2) == I][0]
def E1(psi, phi):
    u, v = psi.modulus(), phi.modulus()
    a0 = (psi.bernoulli(1) if v == 1 else 0) + (phi.bernoulli(1) if u == 1 else 0)
    return R([-a0 / 2] + [sum(psi(n // d) * phi(d) for d in divisors(n)) for n in range(1, PREC)], PREC)
for ps in [psi5, psi5^3]:
    P = E1(G1[0], kappa40) * E1(ps, kappa8)
    chi = G(kappa40 * ps.extend(40) * kappa8.extend(40))
    S = CuspForms(chi, 2)
    V = K^PREC
    Sv = V.subspace([V(list(R(f.qexp(PREC)).padded_list(PREC))) for f in S.basis()])
    print("P in S2(40, chi):", V(list(P.padded_list(PREC))) in Sv,
          " T7 on S2(40, chi):", S.hecke_matrix(7).list(),
          " a_n for n in 7,14,28,35,56,70:", [P[n] for n in [7, 14, 28, 35, 56, 70]])
