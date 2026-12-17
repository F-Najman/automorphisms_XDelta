# express the lc=5 model of N=61 in terms of the final t-coordinate; verify exactly
import itertools
gnew, gmnew, Mtot = load("final2_61")
gold = load("ratbranch_red_61")
F,ft,fw,Y,H,acts = load("final_61")
K = ft.base_ring()
CCp = ComplexField(400)
rn = gnew.change_ring(CCp).roots(multiplicities=False); ro = gold.change_ring(CCp).roots(multiplicities=False)
def mob3(a,b):
    def T(z0,z1,z2): return matrix(CCp,[[z1-z2, -z0*(z1-z2)],[z1-z0, -z2*(z1-z0)]])
    return T(*b).inverse()*T(*a)
def app(M,x): return (M[0,0]*x+M[0,1])/(M[1,0]*x+M[1,1])
for tr in itertools.permutations(range(12),int(3)):
    M = mob3(ro[:3],[rn[i] for i in tr])   # u_old -> u_new
    if all(min(abs(app(M,x)-y) for y in rn)<1e-100 for x in ro):
        M = M/M[1,1] if abs(M[1,1])>1e-50 else M/M[1,0]
        Mq = matrix(QQ,2,2,[c.real().nearby_rational(max_error=1e-60) for c in M.list()])
        print("u_new = Mq(u_old), Mq =", Mq.list())
        break
Mt = Mtot*Mq.change_ring(K)    # t = Mt(u_old)
nz = [c for c in Mt.list() if c!=0]
# scale to make entries nice
Mt = Mt/Mt[1,0] if Mt[1,0]!=0 else Mt
a,b,c,d = Mt.list()
Ru.<u> = K[]
chk = sum(ft[i]*(a*u+b)^i*(c*u+d)^(12-i) for i in range(13))
ratio = chk.leading_coefficient()/gold.leading_coefficient()
print("t = (a u + b)/(c u + d), [a,b,c,d] =", Mt.list())
print("exact check:", chk == ratio*gold.change_ring(K))
print("inverse (u as function of t):", (Mt.inverse()/Mt.inverse()[1,0]).list())
save((gold, Mt), "model61_lc5")
