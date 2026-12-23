x = polygen(QQ)
Kq.<be> = NumberField(x^4 - x^3 + 5*x^2 + x + 1)
P.<a> = Kq[]
b = be
F = -1/2*a^2*b^3 + 1/2*a^3*b + a^2*b^2 - a^2*b + a*b^2 + a*b + 1/2*b^2 + 1/2*a
print("row4 fibre over a root of the quartic: F factors as", F.factor())
