# Smooth quadric rows: express Q = U*V - X*Y, param U=a0b0, V=a1b1, X=a0b1, Y=a1b0 (affine a=a1/a0, b=b1/b0)
def analyze(name, K, Q, C, UVXY):
    P = Q.parent()
    U,V,X,Y = UVXY
    M = matrix(K, [[P(f).monomial_coefficient(g) for g in P.gens()] for f in [U,V,X,Y]])
    assert M.det()!=0
    Minv = M.inverse()
    R.<a,b> = K[]
    vals = [R(1)*1, a*b, b, a]  # U=1 (a0=b0=1), V=ab, X=b, Y=a
    xs = [sum(Minv[i,j]*vals[j] for j in range(4)) for i in range(4)]
    qq = Q(*xs); 
    lam = (U*V - X*Y)
    # check Q proportional to UV-XY
    rat = None
    for mon in Q.monomials():
        if lam.monomial_coefficient(mon)!=0:
            rat = Q.monomial_coefficient(mon)/lam.monomial_coefficient(mon); break
    assert Q == rat*lam, "Q not prop"
    F = C(*xs)
    print("=== ", name)
    print("F(a,b) =", F)
    for v,w in [(a,b),(b,a)]:
        Fv = F.polynomial(v)
        d = Fv.discriminant()
        print(" proj to", w, ": deg in", v, Fv.degree(), "; disc factor:", d.factor())
    return F
