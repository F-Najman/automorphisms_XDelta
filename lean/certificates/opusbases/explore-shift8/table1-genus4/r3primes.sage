load("stab.sage")
import itertools
def pts_of(k, f):
    rts = f.roots()
    if sum(m for r,m in rts)!=f.degree() or any(m>1 for r,m in rts): return None
    return [r for r,m in rts]
def iso_count(k, A, B):
    # number of Mobius maps sending point set A onto B (both lists incl 'inf')
    tri = A[:3]; SB = set(B); cnt=0
    for img in itertools.product(B, repeat=3):
        if len(set(img))<3: continue
        M = mobius_from(k, tri, img)
        if all(mob(k,M,x) in SB for x in A): cnt+=1
    return cnt
out=[]
for p in primes(11, 20000):
    if p % 10 != 1: continue
    k = GF(p); X = polygen(k)
    for ph in (X^2-X-1).roots(multiplicities=False):
        ft = X*(X^10 + (84*ph+31)*X^5 + (80-48*ph))
        ps_ = 1-ph
        fs = X*(X^10 + (84*ps_+31)*X^5 + (80-48*ps_))
        A = pts_of(k, ft); B = pts_of(k, fs)
        if A is None or B is None: continue
        A = A+['inf']; B = B+['inf']
        st = stab_count(k, [A])[0]; ss = stab_count(k,[B])[0]; ic = iso_count(k, A, B)
        out.append((p, ph, st, ss, ic))
        print("p=%d phi=%s: stab_t=%d stab_s=%d #iso(t->s)=%d"%(p, ph, st, ss, ic))
        break
    if len(out)>=4: break
