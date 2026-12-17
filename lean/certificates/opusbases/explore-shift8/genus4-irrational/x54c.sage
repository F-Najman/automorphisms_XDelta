N=54; prec=300
S = CuspForms(Gamma0(N),2)
B = [f.qexp(prec) for f in S.basis()]
u = [B[0]+B[2], B[1], B[2], B[3]]
y = [u[0], u[1], 3*u[2]-u[0], 3*u[3]-u[1]]
print("quad", (y[0]*y[3]-y[1]*y[2]).valuation())
print("cubic", (y[0]^3 - 8*y[1]^3 + y[2]^3 + y[3]^3).valuation())
for f in y: print(f.padded_list(12))
# Mobius stabilizer of roots of w^6-7w^3-8 over C: count via finite field
R.<w> = ZZ[]
g = w^6 - 7*w^3 - 8
for p in [7,13,19,31,37,43,61,67,73,79]:
    F = GF(p); rts = [r for r,_ in g.change_ring(F).roots()]
    if len(rts) == 6 and g.change_ring(F).discriminant() != 0:
        cnt = 0
        for a in F:
          for b in F:
            for c in F:
              for d in F:
                if a*d-b*c == 0: continue
                ok = True
                for r in rts:
                    den = c*r+d
                    if den == 0 or (a*r+b)/den not in rts: ok=False; break
                if ok: cnt += 1
        print(p, "stab", cnt//(p-1), rts)
        break
# dichotomy identity
P.<g0,g1,g2,g3,d0,d1,d2,d3> = QQ[]
I = P.ideal([g0*g3-g1*g2, d0*d3-d1*d2, g0*d3+d0*g3-g1*d2-d1*g2])
T = (g2*d0-g0*d2)*(g1*d0-g0*d1)
print("in I:", T in I, "in rad:", T in I.radical())
for k in range(1,4):
    for m in [1, g0, d0, g0*d0]:
        if m*T^k in I: print("m*T^k in I with k", k, "m", m); break
