import sys
load("lib.sage")
N = int(sys.argv[1])
D = setup(N)
F = D['F']; t=D['t']; w=D['w']; K=D['K']
print("F(t,w) =", F)
print("bidegree:", F.degree(t), F.degree(w))
Kx.<x> = K[]
for (var,other,name) in [(w,t,"disc_w F (branch of t-map)"),(t,w,"disc_t F (branch of w-map)")]:
    d = F.discriminant(var)
    dx = Kx(d.univariate_polynomial())
    print(name, ": degree", dx.degree(), " lead coeff of cubic in var:", F.coefficient({var:3}))
    fa = dx.factor()
    print("   factorization over K:", fa)
    print("   squarefree:", dx.is_squarefree(), " (as binary form of deg 12: mult at oo =", 12-dx.degree(),")")
for k,A in D['ops'].items():
    tn,wn = mobius_of(D,A)
    print(k, " t ->", tn, "   w ->", wn)
