load("stab.sage")
import itertools
Kp.<ph> = NumberField(x^2-x-1)
Dt = (84*ph+31)^2 - 4*(80-48*ph)
print("D_t =", Dt, " norm", Dt.norm().factor(), " D_t factor:", Kp.ideal(Dt).factor())
def pts_of(f):
    rts = f.roots()
    if sum(m for r,m in rts)!=f.degree() or any(m>1 for r,m in rts): return None
    return [r for r,m in rts]
def iso_count(k, A, B):
    tri = A[:3]; SB = set(B); cnt=0
    for img in itertools.product(B, repeat=3):
        if len(set(img))<3: continue
        M = mobius_from(k, tri, img)
        if all(mob(k,M,x) in SB for x in A): cnt+=1
    return cnt
res_t=[]; res_s=[]; res_both=[]
for p in primes(11, 40000):
    if p % 10 != 1: continue
    k = GF(p); X = polygen(k)
    for r in (X^2-X-1).roots(multiplicities=False):
        A = pts_of(X*(X^10 + (84*r+31)*X^5 + (80-48*r)))
        B = pts_of(X*(X^10 + (84*(1-r)+31)*X^5 + (80-48*(1-r))))
        if A is not None and len(res_t)<3:
            res_t.append((p, r, stab_count(k,[A+['inf']])[0]))
        if B is not None and len(res_s)<3:
            res_s.append((p, r, stab_count(k,[B+['inf']])[0]))
        if A is not None and B is not None and len(res_both)<2:
            res_both.append((p, r, iso_count(k, A+['inf'], B+['inf'])))
    if len(res_t)>=3 and len(res_s)>=3 and len(res_both)>=2: break
print("t-config (phi=r): (p, r, stab)", res_t)
print("s-config: (p, r, stab)", res_s)
print("both split: (p, r, #iso)", res_both)
