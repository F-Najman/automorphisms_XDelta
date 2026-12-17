P.<g0,g1,g2,g3,d0,d1,d2,d3> = QQ[]
gens = [g0*g3-g1*g2, g0*d3+d0*g3-g1*d2-d1*g2, d0*d3-d1*d2]
I = P.ideal(gens)
T = (g2*d0-g0*d2)*(g1*d0-g0*d1)
print("dichotomy cofactors:", T.lift(I))
Q.<p0,p1,q0,q1,x0,x1,y0,y1> = QQ[]
h = [p0*y0-x0*q0, p0*y1+p1*y0-x0*q1-x1*q0, p1*y1-x1*q1]
J = Q.ideal(h)
D = p0*q1-p1*q0
for k in range(0,4):
    tgt = D^k*(p0*x1-p1*x0)
    if tgt in J:
        print("k",k, tgt.lift(J)); break
for k in range(0,4):
    tgt = D^k*(q0*y1-q1*y0)
    if tgt in J:
        print("k2",k, tgt.lift(J)); break
