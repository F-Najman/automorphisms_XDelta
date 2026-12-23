# Full system for involutive homologies tau = 1 - 2 P l^T, l(P) = 1, preserving quartic F:
#   (I)  P.gradF(w) = 0 for w in ker l   (4 equations, linear in P)
#   (II) gradF(P) x l = 0                (cubic in P)
#   (N)  l(P) = 1
import sys
R.<al,be,p0,p1,p2> = PolynomialRing(QQ, order='degrevlex')
S.<u,v> = PolynomialRing(R)
T.<x,y,z> = PolynomialRing(QQ)
quartics = {
 34: -x^4 - 6*x^2*y^2 + 8*y^4 - 8*x^2*z^2 + 6*y^2*z^2 + z^4,
 43: x^4 + 2*x^2*y^2 - 3*y^4 + 8*x^2*y*z + 8*y^3*z + 16*x^2*z^2 + 16*y^2*z^2 + 48*y*z^3 + 64*z^4,
 45: x^4 - 21*x^2*y^2 + 9*y^4 + 7*x^2*z^2 + 3*y^2*z^2 + z^4,
}
def charts():
    return [
      ("l=(1,al,be)", (R(1), al, be), (-al*u - be*v, u, v)),
      ("l=(0,1,be)",  (R(0), R(1), be), (u, -be*v, v)),
      ("l=(0,0,1)",   (R(0), R(0), R(1)), (u, v, S(0))),
    ]
def system(F, l, w):
    grads = [F.derivative(t) for t in (x, y, z)]
    P = (p0, p1, p2)
    G = sum(P[i] * S(grads[i](*w)) for i in range(3))
    eqI = [G.monomial_coefficient(u^(3-i)*v^i) for i in range(4)]
    gP = [g(p0, p1, p2) for g in grads]
    eqII = [gP[1]*l[2] - gP[2]*l[1], gP[2]*l[0] - gP[0]*l[2], gP[0]*l[1] - gP[1]*l[0]]
    eqN = [sum(l[i]*P[i] for i in range(3)) - 1]
    return eqI, eqII, eqN
if __name__ == "__main__":
    for N in [34, 43, 45]:
        F = quartics[N]
        print("=== N =", N)
        for (name, l, w) in charts():
            eqI, eqII, eqN = system(F, l, w)
            extra = []
            if name == "l=(0,1,be)": extra = [al]
            if name == "l=(0,0,1)": extra = [al, be]
            J = R.ideal(eqI + eqII + eqN + extra)
            print("  chart", name, " dim", J.dimension())
            if J.is_one():
                print("     no solutions"); continue
            print("     vdim J =", J.vector_space_dimension(), " vdim rad J =", J.radical().vector_space_dimension())
            for Pc in J.minimal_associated_primes():
                print("     component:", Pc.groebner_basis(), " degree", Pc.vector_space_dimension())
            sys.stdout.flush()
