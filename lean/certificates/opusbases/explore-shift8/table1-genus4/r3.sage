K.<z> = CyclotomicField(20)
c1 = -z^6 + 2*z^4 - z^2; c2 = z^6 - 2*z^4 + 2*z^2 - 1; c3 = -z^2
print("c1,c2,c3 minpolys:", c1.minpoly(), c2.minpoly(), c3.minpoly())
z5 = z^4
for c in [c1,c2,c3]:
    print([e for e in range(5) if c==z5^e], [e for e in range(5) if c==-z5^e], c.multiplicative_order() if c.is_unit() else None, c.norm())
P.<s,t> = K[]
F = c1*s^2 + t + c2*s*t^3 + c3*s^3*t^2
Rt.<T> = K[]
# projection to t: cubic in s
Fs = F.polynomial(s)
print("cubic in s:", Fs)
ds = Fs.discriminant()
print("disc_s:", ds.factor())
Ft = F.polynomial(t)
dt = Ft.discriminant()
print("disc_t:", dt.factor())
