K.<z> = CyclotomicField(3)
A = [2, 2*z, 2*z^2]; Bb = [-1, -z, -z^2]
P = A + Bb
def mob_from(src, dst):
    # Mobius with src[i] -> dst[i]
    M1 = matrix(K, [[src[1]-src[2], -src[0]*(src[1]-src[2])],[src[1]-src[0], -src[2]*(src[1]-src[0])]])
    M2 = matrix(K, [[dst[1]-dst[2], -dst[0]*(dst[1]-dst[2])],[dst[1]-dst[0], -dst[2]*(dst[1]-dst[0])]])
    return M2.inverse()*M1
from itertools import permutations
maps = set(); part = 0; tot = 0
for img in permutations(P,int(3)):
    M = mob_from(P[:3], list(img))
    a,b,c,d = M.list()
    ok = all(c*x+d != 0 and (a*x+b)/(c*x+d) in P for x in P)
    if ok:
        tot += 1
        imA = set((a*x+b)/(c*x+d) for x in A)
        if imA == set(A) or imA == set(Bb): part += 1
print("C-stab", tot, "partition-stab", part)
R.<w> = ZZ[]
g = w^6 - 7*w^3 - 8
for p in primes(5, 200):
    F = GF(p); gp = g.change_ring(F)
    if gp.discriminant() == 0: continue
    rts = [r for r,_ in gp.roots()]
    if len(rts) != 6: continue
    cnt = 0
    for a in F:
      for b in F:
        for c in F:
          for d in F:
            if a*d-b*c == 0: continue
            if all(c*r+d != 0 and (a*r+b)/(c*r+d) in rts for r in rts): cnt += 1
    print(p, cnt//(p-1))
    if p > 60: break
