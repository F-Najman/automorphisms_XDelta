load("stab.sage")
K.<w> = CyclotomicField(3)
U = polygen(K,'U')
c = (15*w+7)/13
quad = U^2 + (66*w+88)/13*U + (15*w+7)/13
g5 = (U-1)*(U-c)*quad
pi = 4+3*w; pib = 4+3*w^2
for s in [pi, pib, 13, 13/pi, 13/pib, -pi, -pib]:
    h = (g5(U/s)*s^4)
    if all(x.is_integral() for x in h.list()):
        print("s =", s, ":", h, " rational:", all(x in QQ for x in h.list()))
x = polygen(QQ,'x')
def smallest(classes, cnt, maxp=2000):
    out=[]
    for p in primes(3, maxp):
        r = run_single(p, classes)
        if r is None: continue
        out.append((p,r))
        if len(out)>=4: break
    return out
def run_single(p, classes):
    k = GF(p); cls=[]
    for polys, inf in classes:
        pts=[]
        for f in polys:
            fb = f.change_ring(k)
            if fb.degree()!=f.degree(): return None
            rts = fb.roots()
            if sum(m for r_,m in rts)!=f.degree() or any(m>1 for r_,m in rts): return None
            pts += [r_ for r_,m in rts]
        if inf: pts.append('inf')
        cls.append(pts)
    allp = sum(cls,[])
    if len(set(allp))!=len(allp): return None
    return stab_count(k, cls)[0]
print("row6 (x^3-1)(x^3-28):", smallest([([(x^3-1)*(x^3-28)], False)], 6))
print("row4 x^4-4x^3+9x = x(x-3)(x^2-x-3):", smallest([([x^4-4*x^3+9*x], False)], 4))
print("row4 b(b^2-3b-1) & inf:", smallest([([x^3-3*x^2-x], True)], 4))
g5Z = x^4 + 17*x^3 - 84*x^2 + 221*x + 169
print("row5 g(x^3), g = x^4+17x^3-84x^2+221x+169:", g5Z.factor(), smallest([([g5Z(x^3)], False)], 6))
print("row7 x(x^4-7) & inf:", smallest([([x^5-7*x], True)], 8))
print("row7 R only (octahedron) :", smallest([([x^5-7*x], True)], 24))
print("row7 classes {0,inf} | x^4=7:", smallest([([x], True), ([x^4-7], False)], 8))
