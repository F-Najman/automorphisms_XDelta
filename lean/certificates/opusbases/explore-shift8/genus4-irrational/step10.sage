# reduce the rational branch binary forms (Stoll-Cremona) and pick small leading coeff
import sys, itertools
N = int(sys.argv[1])
g, M = load("ratbranch_%d"%N)
R2.<X,Z> = QQ[]
G = R2(sum(c*X^i*Z^(12-i) for i,c in enumerate(g.list())))
den = lcm([c.denominator() for c in G.coefficients()]); G = G*den
G = G/gcd([ZZ(c) for c in G.coefficients()])
G = G.change_ring(ZZ)
try:
    Gr, Mr = G.reduced_form(return_conjugation=True, prec=600)
except Exception as e:
    print("reduced_form failed:", e); Gr, Mr = G, identity_matrix(ZZ,2)
print("reduced form:", Gr, " conj", Mr)
# try small SL2(Z) moves sending a point with small |G(a,b)| to infinity
best=None
for a in range(-12,13):
    for b in range(0,13):
        if gcd(a,b)!=1: continue
        v = Gr(a,b)
        if v==0: continue
        # matrix with first column (a,b): [[a, c],[b, d]] with ad-bc=1
        _,d0,c0 = xgcd(a,b) # d0*a + c0*b = 1 -> [[a,-c0],[b,d0]]
        T = matrix(ZZ,[[a,-c0],[b,d0]])
        H = Gr(T[0,0]*X+T[0,1]*Z, T[1,0]*X+T[1,1]*Z)
        # shift x -> x + k to reduce coefficients
        for k in range(-6,7):
            H2 = H(X+k*Z,Z)
            sc = (abs(v), max(abs(c) for c in H2.coefficients()))
            if best is None or sc<best[0]: best=(sc,H2,T,k)
print("best leading coeff / height:", best[0])
H = best[1]
Ru.<u> = ZZ[]
h = Ru([H.monomial_coefficient(X^i*Z^(12-i)) for i in range(13)])
print("g(u) =", h)
print("disc:", factor(h.discriminant()))
save(h, "ratbranch_red_%d"%N)
