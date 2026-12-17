load("stab.sage")
R.<w> = QQ[]
Rq = 3*w^4 - 16*w^3 + 18*w^2 - 16*w + 3
print("Rq disc", Rq.discriminant().factor(), Rq.factor())
print("row7 stab {+-1} & roots of R-quartic:", run(QQ, [([w^2-1], False), ([Rq], False)], want=4))
print("row7 stab roots of R (6 pts one class):", run(QQ, [([(w^2-1)*Rq], False)], want=4))
# coordinate u=(m-n)/(m+n): sends 1->0, -1->inf
S.<m,n> = QQ[]
Rhom = (m-n)*(m+n)*(3*m^4 - 16*m^3*n + 18*m^2*n^2 - 16*m*n^3 + 3*n^4)
octic = 23*m^8 - 162*m^7*n + 583*m^6*n^2 - 1134*m^5*n^3 + 1488*m^4*n^4 - 1134*m^3*n^5 + 583*m^2*n^6 - 162*m*n^7 + 23*n^8
T.<u,v> = QQ[]
# m-n = u, m+n = v  => m=(u+v)/2, n=(v-u)/2
sub = lambda f: f(m=(u+v)/2, n=(v-u)/2) if False else f.subs({m:(u+v)/2, n:(v-u)/2})
Rm = T(Rhom.subs({m:(u+v)/2, n:(v-u)/2})); Om = T(octic.subs({m:(u+v)/2, n:(v-u)/2}))
print("R in (u,v):", Rm.factor()); print("octic in (u,v):", Om.factor())
