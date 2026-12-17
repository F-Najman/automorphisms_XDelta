K.<z> = CyclotomicField(20)
c1 = -z^6 + 2*z^4 - z^2; c2 = z^6 - 2*z^4 + 2*z^2 - 1; c3 = -z^2
I = c3/(c1*c2)
print("I =", I, " minpoly", I.minpoly(), " I^2==1?", I^2==1, " abs:", [abs(e(I)) for e in K.embeddings(CC)][:2])
print("c1 minpoly", c1.minpoly(), "norm", c1.norm(), " c2", c2.minpoly())
z5 = z^4
print("c1/(zeta) forms:", [(c1/(-z5^e)).minpoly() for e in range(5)])
