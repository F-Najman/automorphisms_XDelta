N=54; prec=300
S = CuspForms(Gamma0(N),2)
B = [f.qexp(prec) for f in S.basis()]
u = [B[0]+B[2], B[1], B[2], B[3]]   # u0 u3 = u1 u2
assert (u[0]*u[3]-u[1]*u[2]).valuation() >= prec-5
# cubic relations among u (20 cubic monomials); modulo quadric multiples
from itertools import combinations_with_replacement as cwr
mons = list(cwr(range(4),3))
def prod(m):
    r = 1
    for i in m: r *= u[i]
    return r
M = matrix(QQ,[prod(m).padded_list(prec) for m in mons])
K = M.left_kernel()
print("cubic relations", K.dimension())
R.<a0,a1,a2,a3> = QQ[]
A = [a0,a1,a2,a3]
def pm(m):
    r = R(1)
    for i in m: r *= A[i]
    return r
rels = [sum(c*pm(m) for c,m in zip(v,mons)) for v in K.basis()]
Qp = a0*a3-a1*a2
I = R.ideal([Qp])
# substitute r = (1,t,s,ts)
P.<t,s> = QQ[]
subs = {a0:1,a1:t,a2:s,a3:t*s}
Fs = [P(r.subs(subs)) for r in rels]
for F in Fs: print("F:", F.factor())

G = gcd(Fs)
print("gcd", G.factor())
F = Fs[0]
for f in Fs: 
    if f.degree() > 0: F = gcd(F, f) if False else F
F = [f for f in Fs if f != 0][0]
print("F bidegree", F.degree(t), F.degree(s))
Rs.<S> = PolynomialRing(FractionField(PolynomialRing(QQ,'T')))
T = Rs.base_ring().gen()
FS = F.subs(t=T, s=S) if False else None
PT.<T> = QQ[]
PTS.<S> = PT[]
FS = PTS(sum(c*T^e[0]*S^e[1] for e,c in F.dict().items()))
D1 = FS.discriminant()
print("disc_s:", D1.factor())
PS.<S2> = QQ[]
PST.<T2> = PS[]
FT = PST(sum(c*T2^e[0]*S2^e[1] for e,c in F.dict().items()))
D2 = FT.discriminant()
print("disc_t:", D2.factor())
print("F =", F)
