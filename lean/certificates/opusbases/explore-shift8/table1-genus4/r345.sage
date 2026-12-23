load("smooth.sage")
# row 4
P.<x0,x1,x2,x3> = QQ[]
Q = x0^2 + x1^2 - x2^2 - x3^2
C = x0^3 + x1^3 - x0*x2^2 + 2*x1*x2^2 - 2*x0*x2*x3 + 2*x1*x2*x3 + 2*x0*x3^2 - x1*x3^2
C2 = x0*x1^2 - x1^3 - 2*x1*x2^2 + 2*x0*x2*x3 - 2*x1*x2*x3 - 3*x0*x3^2 + x1*x3^2
# (x0-x2)(x0+x2) = (x3-x1)(x3+x1): U=x0-x2, V=x0+x2, X=x3-x1, Y=x3+x1
F4 = analyze("row4 C", QQ, Q, C, [x0-x2, x0+x2, x3-x1, x3+x1])
F4b = analyze("row4 C2", QQ, Q, C2, [x0-x2, x0+x2, x3-x1, x3+x1])
# row 5
K.<z> = CyclotomicField(12)
P.<x0,x1,x2,x3> = K[]
w = z^4  # primitive cube root of unity? check
assert w^2+w+1==0
Q = x0^2 - x0*x1 + x1^2 - x2*x3
C = x0^2*x1 + 1/2*x1^3 + (-1/4*z^2 - 1/12)*x2^3 + 5/12*x0*x2*x3 - 1/12*x1*x2*x3 + (1/4*z^2 - 1/3)*x3^3
# x0^2-x0x1+x1^2 = (x0 + w x1)(x0 + w^2 x1)
assert (x0 + w*x1)*(x0+w^2*x1) == x0^2 - x0*x1 + x1^2
F5 = analyze("row5", K, Q, C, [x0 + w*x1, x0 + w^2*x1, x2, x3])
