# Atkin-Lehner eigenvalue multiplicities on S_2(Gamma0(69)) (exploration only).
# w23 = +1 only on 69a (= y0), so the minus coordinates y1..y6 of forms.py are the w23 = -1 part;
# on it w3 (= w69 up to sign) has eigenvalues +1 (multiplicity 4) and -1 (multiplicity 2): this is
# the involution J of the elliptic normal sextic E (V+ of dimension 4, V- of dimension 2).
MS = ModularSymbols(69, 2, sign=1).cuspidal_subspace()
for d in [3, 23, 69]:
    print(d, MS.atkin_lehner_operator(d).matrix().charpoly().factor())
