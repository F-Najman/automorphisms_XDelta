# Final models for rows 6 and 7 (N=28), verified on q-expansions to precision PREC
PREC = 220
K.<w> = CyclotomicField(3)   # w = omega
R.<q> = PowerSeriesRing(K, default_prec=PREC)
def eta_prod(r):  # r: dict delta->exponent
    s = sum(d*e for d,e in r.items()); assert s % 24 == 0
    f = R(1)
    for d,e in r.items():
        f *= prod((1-q^(d*n)) for n in range(1, PREC//d+2)).add_bigoh(PREC)^e
    return (q^(s//24)*f).add_bigoh(PREC)
f14  = eta_prod({1:1,2:1,7:1,14:1})
f14_2 = eta_prod({2:1,4:1,14:1,28:1})
x0 = f14 + f14_2; x1 = f14_2
print("x0 =", x0.add_bigoh(12)); print("x1 =", x1.add_bigoh(12))
D = DirichletGroup(28, K)
def newform_series(chi):
    S = CuspForms(chi, 2); B = S.q_expansion_basis(PREC)
    assert len(B)==1
    return R([K(c) for c in B[0].padded_list(PREC)], PREC)
cub = [chi for chi in D if chi.order()==3]
for chi in cub: print("cubic chi: chi(3) =", chi(3), " chi(-1)=", chi(-1))
chiA = [chi for chi in cub if chi(3)==w][0]; chiB = [chi for chi in cub if chi(3)==w^2][0]
g = newform_series(chiA); gb = newform_series(chiB)
print("g (chi(3)=w) =", g.add_bigoh(12)); print("gbar =", gb.add_bigoh(12))
# Row 6 model
Q6 = g*gb - (x0^2 + 3*x1^2)
C6 = x0^3 - 9*x0*x1^2 + (1+3*w)*g^3 + (1+3*w^2)*gb^3
C6b = x0^3 - 9*x0*x1^2 + (1+3*w^2)*g^3 + (1+3*w)*gb^3
print("ROW6 quadric x2x3=x0^2+3x1^2 holds:", Q6 == 0, "; cubic (1+3w)g^3+(1+3wb)gb^3 version:", C6==0, "; swapped version:", C6b==0)
# Row 7: chi_28 = chi_{-4} chi_{-7}
chi28 = [chi for chi in D if chi.order()==2 and chi.conductor()==28][0]
S = CuspForms(chi28, 2); B = S.q_expansion_basis(PREC)
y2, y3 = [R([K(c) for c in b.padded_list(PREC)], PREC) for b in B]
print("x2 =", y2.add_bigoh(12)); print("x3 =", y3.add_bigoh(12))
Z = x0 - 3*x1; W = x0 + x1; X = y2 - y3; Y = y2 + 3*y3
# find relations: cone a W^2 + b X Y? and cubic Z^3 + c W^2 Z + d W(7X^2 - Y^2)
import itertools
mons2 = [W^2, X*Y, X^2, Y^2, X*W, Y*W, Z*W, Z*X, Z*Y, Z^2]
M = matrix(K, [m.padded_list(PREC) for m in mons2]); print("ROW7 quadric relations among [W^2,XY,X^2,Y^2,XW,YW,ZW,ZX,ZY,Z^2]:", M.left_kernel().basis())
mons3 = [Z^3, W^2*Z, W*X^2, W*Y^2, W^3]
M = matrix(K, [m.padded_list(PREC) for m in mons3]); print("ROW7 cubic relations among [Z^3, W^2 Z, W X^2, W Y^2, W^3]:", M.left_kernel().basis())
