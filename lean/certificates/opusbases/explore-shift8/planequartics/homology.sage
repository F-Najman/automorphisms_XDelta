# Involutive homologies tau = 1 - 2 P l^T (l(P)=1) preserving a plane quartic F.
# Necessary and sufficient: for all w in ker(l):  P.gradF(w) = 0  and  w.gradF(P) = 0.
# Chart by chart in l; the first condition is LINEAR in P: M(alpha,beta) * P = 0, M a 4x3 matrix.
import sys
R.<al,be> = PolynomialRing(QQ, order='degrevlex')
S.<u,v> = PolynomialRing(R)
T.<x,y,z> = PolynomialRing(QQ)

quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}

def charts():
    # (name, l as vector over R, kernel parametrisation w(u,v))
    return [
      ("l=(1,al,be)", (R(1), al, be), (-al*u - be*v, u, v)),
      ("l=(0,1,be)",  (R(0), R(1), be), (u, -be*v, v)),
      ("l=(0,0,1)",   (R(0), R(0), R(1)), (u, v, S(0))),
    ]

def Mmatrix(F, w):
    grads = [F.derivative(t) for t in (x, y, z)]
    cols = []
    for G in grads:
        Gw = G(*w)           # in S = R[u,v]
        Gw = S(Gw)
        cols.append([Gw.monomial_coefficient(u^(3-i)*v^i) for i in range(4)])
    return matrix(R, 4, 3, lambda i, j: cols[j][i])

def analyse(N, F):
    print("=== N =", N, " F =", F)
    # smoothness
    J = T.ideal([F.derivative(t) for t in (x,y,z)])
    print("   smooth:", J.radical() == T.ideal([x,y,z]) or J.dimension() == 0)
    for (name, l, w) in charts():
        M = Mmatrix(F, w)
        mins = [m for m in M.minors(3)]
        I = R.ideal(mins)
        print("  chart", name)
        print("    M =", M.rows())
        print("    minors: degrees", [m.degree() for m in mins], " #terms", [len(m.monomials()) for m in mins])
        gb = I.groebner_basis()
        print("    GB of minors ideal:", gb)
        if I.is_one():
            continue
        if R.ideal(gb).dimension() > 0:
            print("    POSITIVE DIMENSIONAL")
        rad = I.radical()
        print("    radical:", rad.gens(), " vdim(I) =", I.vector_space_dimension() if I.dimension()==0 else None,
              " vdim(rad) =", rad.vector_space_dimension() if rad.dimension()==0 else None)
        for Pc in rad.minimal_associated_primes():
            print("      component:", Pc.gens(), " degree", Pc.vector_space_dimension())
    sys.stdout.flush()

for N in [34, 43, 45]:
    analyse(N, quartics[N])
