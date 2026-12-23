R.<s> = QQ[]
q = 8*s^3 - 8*s^2 + 1
q0 = q; q1 = q.derivative(); q2 = q.derivative(2)/2; q3 = q.derivative(3)/6
print("q3 =", q3)
C1 = 3*q1^2 - 8*q0*q2
C2 = q1*q2 - 6*q0*q3
print("C1 =", C1); print("C2 =", C2)
g, A, B = xgcd(C1, C2)
print("gcd =", g); print("A =", A); print("B =", B)
print("check:", A*C1 + B*C2 == g)
print("factor q:", q.factor())
# bezout q, q'
g2, A2, B2 = xgcd(q, q.derivative()); print("q,q' gcd", g2, A2, B2)
# permutation cases
K.<r> = QuadraticField(5)
s2 = QQ(1)/2; s3 = (1+r)/4; s4 = (1-r)/4
S = {2:s2, 3:s3, 4:s4}
import itertools
for perm in itertools.permutations([2,3,4]):
    pi = dict(zip([2,3,4], perm))
    N = (S[3]-S[2])*(S[pi[2]]-S[pi[4]]) - (S[4]-S[2])*(S[pi[2]]-S[pi[3]])
    print(perm, "N =", N, " norm:", N.norm())
