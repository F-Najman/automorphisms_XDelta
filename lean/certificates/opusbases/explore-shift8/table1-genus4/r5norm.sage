K.<z> = CyclotomicField(12)
w = z^4  # zeta3
U = polygen(K,'U')
pb = U^4 + (-51/13*z^2 + 68/13)*U^3 + (1260/169*z^2 - 588/169)*U^2 + (-612/169*z^2 - 289/169)*U + 15/169*z^2 - 176/169
rts = [rr for rr,m in pb.roots()]
c = rts[1]; d1, d2 = rts[2], rts[3]
pi = 4+3*w
print("c == conj(pi)/pi ?", c == pi.conjugate()/pi if hasattr(pi,'conjugate') else None, c, (pi^2).minpoly())
for s in [pi, pi^2, 13, 13/pi, pi.galois_conjugates(K)[1] if False else None]:
    if s is None: continue
    q = (pb(U/s)*s^4).monic() if False else pb(U/s)*s^4
    print("s=",s, " poly in T''=s*T:", q, " integral:", all(cc.is_integral() for cc in q.list()))
print("d1+d2 =", d1+d2, (d1+d2).minpoly(), " d1*d2 =", d1*d2, d1*d2==c)
print("J2^2 = (d1+d2)^2/c =", ((d1+d2)^2/c), ((d1+d2)^2/c).minpoly())
print("J1^2 = (1+c)^2/c =", ((1+c)^2/c), ((1+c)^2/c).minpoly())
