load("stab.sage")
PREC = 160
K.<w> = CyclotomicField(3)
R.<q> = PowerSeriesRing(K, default_prec=PREC)
def ser(f): return R([K(c) for c in f.padded_list(PREC)], PREC)
B0 = CuspForms(Gamma0(26),2).q_expansion_basis(PREC)
x0, x1 = [ser(b) for b in B0]
D = DirichletGroup(26, K)
chi13 = [c for c in D if c.order()==2][0]
x2q, x3q = [ser(b) for b in CuspForms(chi13,2).q_expansion_basis(PREC)]
print("row4/5 x0 =", x0.add_bigoh(10), "; x1 =", x1.add_bigoh(10))
print("row4 x2 =", x2q.add_bigoh(10), "; x3 =", x3q.add_bigoh(10))
print("ROW4 quadric x0^2+x1^2=x2^2+x3^2:", x0^2+x1^2-x2q^2-x3q^2==0)
C4 = x0^3 + x1^3 - x0*x2q^2 + 2*x1*x2q^2 - 2*x0*x2q*x3q + 2*x1*x2q*x3q + 2*x0*x3q^2 - x1*x3q^2
print("ROW4 cubic holds:", C4==0)
# row 5
cub = [c for c in D if c.order()==3]
for c in cub: print(" cubic char mod 26: chi(7) =", c(7), "(7 generates (Z/26)^x)")
chiA = [c for c in cub if c(7)==w][0]; chiB=[c for c in cub if c(7)==w^2][0]
y2 = ser(CuspForms(chiA,2).q_expansion_basis(PREC)[0]); y3 = ser(CuspForms(chiB,2).q_expansion_basis(PREC)[0])
print("row5 x2 (chi(7)=w) =", y2.add_bigoh(10)); print("row5 x3 =", y3.add_bigoh(10))
pi = 4+3*w; pib = 4+3*w^2
print("ROW5 quadric x2x3 = x0^2-x0x1+x1^2:", y2*y3 == x0^2-x0*x1+x1^2)
for (A,B) in [(pi,pib),(pib,pi),(-pi,-pib),(-pib,-pi)]:
    print("  cubic (x0+x1)(5x0^2+x0x1+5x1^2) = A x2^3 + B x3^3 with (A,B)=",(A,B), ":", (x0+x1)*(5*x0^2+x0*x1+5*x1^2) == A*y2^3 + B*y3^3)
# Row 5 branch polynomial in clean model: u=x0+w x1, v=x0+w^2 x1; uv = x2 x3; param u=1, v=ab, x2=b, x3=a
P.<a,b> = K[]
u = 1; v = a*b
x0e = (w^2*u - w*v)/(w^2 - w); x1e = (v - u)/(w^2 - w)  # solve u=x0+w x1, v = x0 + w^2 x1
assert x0e + w*x1e == u and x0e + w^2*x1e == v
for (A,B) in [(pi,pib),(pib,pi),(-pi,-pib),(-pib,-pi)]:
    if (x0+x1)*(5*x0^2+x0*x1+5*x1^2) == A*y2^3 + B*y3^3: AB=(A,B)
A,B = AB
F = P((x0e+x1e)*(5*x0e^2+x0e*x1e+5*x1e^2) - A*b^3 - B*a^3)
print("ROW5 F(a,b) =", F)
for var,oth in [(a,b),(b,a)]:
    d = F.polynomial(var).discriminant()
    print("  disc wrt", var, ":", d.factor())
