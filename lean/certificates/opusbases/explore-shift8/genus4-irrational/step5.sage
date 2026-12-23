# numerical Mobius stabilizers of B_t, B_w over C; compatible pairs
import sys, itertools
load("lib.sage")
N = int(sys.argv[1])
D = setup(N)
F = D['F']; t=D['t']; w=D['w']; K=D['K']
CCp = ComplexField(1000)
emb = K.embeddings(CCp)
emb = [e for e in emb if e(K.gen()).imag()>0][0]
def branch(var):
    d = F.discriminant(var).univariate_polynomial()
    return d.change_ring(emb).roots(multiplicities=False)
def mob3(a,b):
    # Mobius sending a0,a1,a2 -> b0,b1,b2 ; return 2x2 matrix
    def to01inf(z0,z1,z2):  # map z0->0, z1->1, z2->inf: x -> (x-z0)(z1-z2)/((x-z2)(z1-z0))
        return matrix(CCp,[[z1-z2, -z0*(z1-z2)],[z1-z0, -z2*(z1-z0)]])
    return to01inf(*b).inverse()*to01inf(*a)
def app(M,x): return (M[0,0]*x+M[0,1])/(M[1,0]*x+M[1,1])
def stab(B, tol=1e-200):
    res = []
    for trip in itertools.permutations(range(len(B)),int(3)):
        M = mob3(B[:3],[B[i] for i in trip])
        perm = []
        ok = True
        for x in B:
            y = app(M,x)
            ds = [abs(y-z) for z in B]
            j = min(range(len(B)), key=lambda k: ds[k])
            if ds[j] > tol: ok=False; break
            perm.append(j)
        if ok:
            M = M/M[1,1] if abs(M[1,1])>1e-50 else M/M[1,0]
            res.append((M,perm))
    return res
Bt = branch(w); Bw = branch(t)
print(len(Bt),len(Bw))
St = stab(Bt); Sw = stab(Bw)
print("N=%d  #Stab_C(B_t) = %d   #Stab_C(B_w) = %d"%(N,len(St),len(Sw)))
for M,perm in St:
    print("  t-stab elt: ", [c.n(30) for c in M.list()], " perm", perm)
for M,perm in Sw:
    print("  w-stab elt: ", [c.n(30) for c in M.list()], " perm", perm)
# compatible pairs: F(m1 t, m2 w) proportional to F  (numerically via evaluating at random points)
import random
def Fnum(x,y): return F.change_ring(emb)(x,y)
pairs = 0
for M1,_ in St:
    for M2,_ in Sw:
        # homogenize: F(m1 t, m2 w)*(c1 t+d1)^3 (c2 w + d2)^3 vs F
        vals = []
        for k in range(6):
            x = CCp(random.random(),random.random()); y = CCp(random.random(),random.random())
            num = Fnum(app(M1,x),app(M2,y))*(M1[1,0]*x+M1[1,1])^3*(M2[1,0]*y+M2[1,1])^3
            vals.append(num/Fnum(x,y))
        if max(abs(v-vals[0]) for v in vals) < 1e-150*abs(vals[0]):
            pairs += 1
            print("  compatible pair: m1=",[c.n(20) for c in M1.list()]," m2=",[c.n(20) for c in M2.list()])
print("number of ruling-preserving automorphisms (compatible pairs):", pairs)
# swaps: t -> m(w), w -> m'(t): F(m(w), m'(t)) prop F(t,w), m: Bw->Bt
sw = 0
for trip in itertools.permutations(range(int(12)),int(3)):
    M1 = mob3(Bw[:3],[Bt[i] for i in trip])  # w-line -> t-line
    if not all(min(abs(app(M1,x)-z) for z in Bt) < 1e-200 for x in Bw): continue
    for trip2 in itertools.permutations(range(int(12)),int(3)):
        M2 = mob3(Bt[:3],[Bw[i] for i in trip2])
        if not all(min(abs(app(M2,x)-z) for z in Bw) < 1e-200 for x in Bt): continue
        vals = []
        for k in range(6):
            x = CCp(random.random(),random.random()); y = CCp(random.random(),random.random())
            # new point: t' = M1(w), w' = M2(t); check F(t',w') ∝ F(t,w)
            num = Fnum(app(M1,y),app(M2,x))*(M1[1,0]*y+M1[1,1])^3*(M2[1,0]*x+M2[1,1])^3
            vals.append(num/Fnum(x,y))
        if max(abs(v-vals[0]) for v in vals) < 1e-150*abs(vals[0]):
            sw += 1
print("number of ruling-swapping automorphisms:", sw, "  => #Aut =", pairs+sw)
save((Bt,Bw), "branchnum_%d"%N)
