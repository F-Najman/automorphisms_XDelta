Kp.<ph> = NumberField(x^2-x-1)
I = ph^4
P.<s,t> = Kp[]
F = s^2 + t + s*t^3 + I*s^3*t^2
dt = F.polynomial(s).discriminant()
print("disc_s (t-proj):", dt.factor())
ds = F.polynomial(t).discriminant()
print("disc_t (s-proj):", ds.factor())
T = polygen(Kp,'T')
qt = 4*I*T^2 - (1+18*I-27*I^2)*T + 4
print("qt(T'/4)*4/I monic:", (qt(T/4)*4/I).monic(), (qt(T/4)*4/I))
for p in [1601, 2801, 3001, 4001, 4201]:
    k = GF(p); X = polygen(k)
    for r in (X^2-X-1).roots(multiplicities=False):
        f = X^10 + (84*r+31)*X^5 + (80-48*r)
        print(p, r, [ (g.degree(),e) for g,e in f.factor()])
