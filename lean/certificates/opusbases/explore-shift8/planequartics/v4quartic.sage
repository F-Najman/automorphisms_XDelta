# V4-symmetric quartic F = (1/2) X^T m X, X = (x^2,y^2,z^2).  Homology (P,l): l_i ~ p_i A_i, A = m S, S = (p_i^2).
# Conditions at the three points of l on the coordinate lines give 3 quartics in S.
R.<S0,S1,S2> = PolynomialRing(QQ)
def setup(c):  # c = (c00,c11,c22,c01,c12,c02): F = c00 x^4 + c11 y^4 + c22 z^4 + c01 x^2y^2 + c12 y^2z^2 + c02 x^2z^2
    c00,c11,c22,c01,c12,c02 = c
    m = matrix(QQ, [[2*c00, c01, c02],[c01, 2*c11, c12],[c02, c12, 2*c22]])
    S = vector(R, [S0,S1,S2]); A = m*S
    def eq(i, j):
        # point of l on x_k = 0 (k the third index): relation between (p_i,p_j) and (l_i,l_j)
        return A[j]*(m[i,i]*S[j]*A[j]^2 + m[i,j]*S[i]*A[i]^2) - A[i]*(m[i,j]*S[j]*A[j]^2 + m[j,j]*S[i]*A[i]^2)
    return m, A, [eq(1,2), eq(0,2), eq(0,1)]
for N, c in [(34, (-1, 8, 1, -6, 6, -8)), (45, (1, 9, 1, -21, 3, 7))]:
    m, A, eqs = setup(c)
    print("N =", N, " m =", m.rows(), " det m =", m.det())
    I = R.ideal(eqs)
    print("   ideal of 3 quartics: dim", I.dimension())
    bad = S0*S1*S2*A[0]*A[1]*A[2]
    Isat = I.saturation(R.ideal(bad))[0]
    print("   saturated at S0S1S2A0A1A2: ", Isat.groebner_basis())
    for Pc in I.minimal_associated_primes():
        print("      component:", Pc.groebner_basis())
