load("stab.sage")
K.<z> = CyclotomicField(20)
R.<T> = K[]
at = 157/2*z^6 - 115/4*z^4 + 115/4*z^2 - 157/2; bt = -z^6
as_ = -199/4*z^6 + 157/2*z^4 - 199/4*z^2; bs = z^6 - z^4 + z^2 - 1
print("inv t:", (at^2/bt), (at^2/bt).minpoly())
print("inv s:", (as_^2/bs), (as_^2/bs).minpoly())
print("t-proj:", run(K, [([T, T^10 + at*T^5 + bt], True)], want=3))
print("s-proj:", run(K, [([T, T^10 + as_*T^5 + bs], True)], want=3))
