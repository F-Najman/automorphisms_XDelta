load("stab.sage")
K.<z> = CyclotomicField(12)
R.<T> = K[]
polys_b = [T^3-1, T^3 + 15/13*z^2 - 7/13, T^3 - 42/13*z^3 - 33/13*z^2 + 30/13*z + 44/13, T^3 + 42/13*z^3 - 33/13*z^2 - 30/13*z + 44/13]
polys_a = [T^3-1, T^3 - 15/13*z^2 + 8/13, T^3 - 12/13*z^3 + 33/13*z^2 - 30/13*z + 11/13, T^3 + 12/13*z^3 + 33/13*z^2 + 30/13*z + 11/13]
for p in polys_b: print("b const", (-p[0]), (-p[0]).minpoly(), (-p[0]).norm())
print("b-proj:", run(K, [(polys_b, False)], want=3))
print("a-proj:", run(K, [(polys_a, False)], want=3))
# product polynomial in U=T^3
U = polygen(K,'U')
pb = prod(p(U^(1/1)) if False else (U + p[0]) for p in polys_b)
print("b-proj quartic in U=b^3:", pb)
pa = prod((U + p[0]) for p in polys_a)
print("a-proj quartic in U=a^3:", pa)
