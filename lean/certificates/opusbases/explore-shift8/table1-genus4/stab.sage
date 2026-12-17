# Mobius stabilizer of marked point classes over F_p (upper bound for C-count; equal for good p)
import itertools
def classes_mod(prime_ideal, classes):
    # classes: list of (list of polys over K, include_inf bool)
    k = prime_ideal.residue_field()
    out = []
    for polys, inf in classes:
        pts = []
        for f in polys:
            fb = f.change_ring(k) if f.base_ring()!=QQ else f.change_ring(k)
            if fb.degree() != f.degree(): return None
            rts = fb.roots()
            if sum(m for r,m in rts) != f.degree() or any(m>1 for r,m in rts): return None
            pts += [r for r,m in rts]
        if inf: pts.append('inf')
        out.append(pts)
    allp = sum(out, [])
    if len(set(allp)) != len(allp): return None
    return k, out
def mob(k, M, x):
    a,b,c,d = M
    if x=='inf':
        return 'inf' if c==0 else a/c
    den = c*x+d
    if den==0: return 'inf'
    return (a*x+b)/den
def mobius_from(k, src, dst):
    # unique Mobius sending src triple to dst triple; build via cross-ratio maps to (0,1,inf)
    def to_std(p):
        # matrix sending p0->0, p1->1, p2->inf
        p0,p1,p2 = p
        def col(x): return (k(1),k(0)) if x=='inf' else (x,k(1))
        # M(x) = (x-p0)(p1-p2)/((x-p2)(p1-p0)) in homogeneous form
        A = matrix(k, 2, 2, [col(p0)[0], col(p2)[0], col(p0)[1], col(p2)[1]])  # columns p0,p2 -> send e1->p0(0? ) 
        # inverse of A sends p0->[1:0]=inf? use direct: matrix N with N*p0 ~ (0,1), N*p2 ~ (1,0), N*p1 ~ (1,1)
        Ainv = A.inverse()  # Ainv*p0 = e1, Ainv*p2 = e2
        v = Ainv*vector(k, col(p1))  # = (s,t)
        # scale so p1 -> (1,1): diag(1/s,1/t)
        D = diagonal_matrix(k, [1/v[0], 1/v[1]])
        return D*Ainv  # sends p0->e1 (=[1:0]=inf), p2->e2 (=0), p1->[1:1]
    Ms = to_std(src); Md = to_std(dst)
    M = Md.inverse()*Ms
    return (M[0,0],M[0,1],M[1,0],M[1,1])
def stab_count(k, cls):
    allp = sum(cls, [])
    lab = {}
    for i,c in enumerate(cls):
        for x in c: lab[x]=i
    # base triple: choose from smallest classes
    order = sorted(allp, key=lambda x: len(cls[lab[x]]))
    tri = order[:3]
    cands = [ [y for y in allp if lab[y]==lab[x]] for x in tri]
    S = set(allp); cnt = 0; elts=[]
    for img in itertools.product(*cands):
        if len(set(img))<3: continue
        M = mobius_from(k, tri, img)
        ok = all((mob(k,M,x) in S) and lab[mob(k,M,x)]==lab[x] for x in allp)
        if ok: cnt+=1; elts.append(M)
    return cnt, elts
def run(K, classes, maxp=400, want=6):
    res = []
    for p in primes(3, 100000):
        if len(res)>=want: break
        if K is QQ:
            Ps = [ZZ.ideal(p)]
            k0 = GF(p)
        else:
            if K.discriminant() % p == 0: continue
            Ps = K.primes_above(p)
            Ps = [P for P in Ps if P.residue_class_degree()==1]
        for P in Ps[:1]:
            if K is QQ:
                k = GF(p); out=[]
                bad=False
                for polys, inf in classes:
                    pts=[]
                    for f in polys:
                        try:
                            fb = f.change_ring(k)
                        except Exception: bad=True; break
                        if fb.degree()!=f.degree(): bad=True;break
                        rts = fb.roots()
                        if sum(m for r,m in rts)!=f.degree() or any(m>1 for r,m in rts): bad=True;break
                        pts+=[r for r,m in rts]
                    if bad: break
                    if inf: pts.append('inf')
                    out.append(pts)
                if bad: continue
                allp=sum(out,[])
                if len(set(allp))!=len(allp): continue
                r = (k,out)
            else:
                try:
                    r = classes_mod(P, classes)
                except (ZeroDivisionError, ValueError):
                    r = None
            if r is None: continue
            k, cls = r
            c,_ = stab_count(k, cls)
            res.append((p,c))
    return res
