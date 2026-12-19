# Shared data for the X₀(60) branch-point certificates (loaded by points.sage, hyper.sage, stab.sage).
# Coordinates x0..x6 are Sage's echelon basis of S₂(Γ₀(60)) (x_k = q^{k+1} + O(q^8)); the ten
# quadrics are the echelon basis of the quadratic relations; v = (2,0,1,0,-1,0,1) is the vertex and
# h = (1,0,1,0,-1,0,2) the w₁₅-fixed hyperplane. The twelve points B = V(Q) ∩ {h = 0} lie over
# ℚ(√−3, √5); they are scaled by 4 (x6 = 4) and sorted, which fixes their indices 0..11.
import itertools
Kf.<s3,s5> = NumberField([polygen(QQ)^2+3, polygen(QQ)^2-5])
R7 = PolynomialRing(Kf, ['x%d' % i for i in range(7)]); X = R7.gens()
x0,x1,x2,x3,x4,x5,x6 = X
Qs = [-x1^2 + x0*x2 + x3*x5 - x2*x6 - x4*x6 + x6^2, -x1*x2 + x0*x3 + x1*x6 - 2*x3*x6,
-x2^2 + x0*x4 - x3*x5 + x5^2 + x2*x6 - x4*x6 - 2*x6^2, -x2*x3 - x3*x4 + x0*x5 - 2*x5*x6,
-x3^2 + x0*x6 + x2*x6 - x4*x6 - x6^2, -x2^2 + x1*x3 - x3*x5 + 2*x2*x6 - x6^2,
-x2*x3 + x1*x4 - x3*x4 + x1*x6, -x3^2 + x1*x5 - x3*x5,
-x3^2 + x2*x4 - x3*x5 + x5^2 + x2*x6 - x4*x6 - x6^2, -x3*x4 + x2*x5 - x3*x6 - x5*x6]
hv = vector(Kf,[1,0,1,0,-1,0,2]); hl = sum(hv[i]*X[i] for i in range(7))
vv = vector(Kf,[2,0,1,0,-1,0,1])

def K4(a):
    a = Kf(a); A, B = list(a); a0, a1 = list(A); b0, b1 = list(B)
    return (QQ(a0), QQ(a1), QQ(b0), QQ(b1))      # a = a0 + a1 √5 + (b0 + b1 √5) √−3
def isint(a): return all(t in ZZ for t in K4(a))
def klit(a):
    assert isint(a), a
    a0,a1,b0,b1 = K4(a)
    return "⟨⟨%d, %d⟩, ⟨%d, %d⟩⟩" % (a0,a1,b0,b1)
def kvec(v): return "![" + ", ".join(klit(c) for c in v) + "]"
def den(vs):
    return lcm([t.denominator() for a in vs for t in K4(a)])
def lst(l): return "[" + ", ".join(map(str,l)) + "]"
def vecs(l): return "![" + ", ".join(map(str,l)) + "]"

# the twelve points
R7q = PolynomialRing(QQ, ['x%d' % i for i in range(7)]); Xq = R7q.gens()
def toq(f): return R7q(str(f))
I = R7q.ideal([toq(Q) for Q in Qs] + [toq(hl)])
Ka.<aa> = Kf.absolute_field(); frm, to = Ka.structure()
RK = PolynomialRing(Ka, ['x%d' % i for i in range(7)])
pts = []
with proof.WithProof('polynomial', False):
  for c in I.radical().primary_decomposition():
    J = RK.ideal([RK(str(g)) for g in c.gens()] + [RK.gen(6) - 4])
    for pt in J.variety():
        pts.append(vector(Kf, [frm(pt[RK.gen(i)]) for i in range(7)]))
pts.sort(key=lambda P: [K4(c) for c in P])
assert len(pts) == 12
for P in pts:
    assert all(Q(*P) == 0 for Q in Qs) and hv*P == 0 and all(isint(c) for c in P)
H6 = [0,1,2,3,5,6]          # coordinates on h = 0 (x4 = x0 + x2 + 2 x6)
P6 = [vector(Kf,[P[j] for j in H6]) for P in pts]
six = list(itertools.combinations(range(12), 6))
dep = set(S for S in six if matrix(Kf,[P6[i] for i in S]).rank() <= 5)
assert len(dep) == 68
pp, r5, r3 = 1009, GF(1009)(244), GF(1009)(260)
assert r5^2 == 5 and r3^2 == -3
def red(a):
    a0,a1,b0,b1 = K4(a); F = GF(pp)
    return F(a0) + F(a1)*r5 + (F(b0) + F(b1)*r5)*r3
PP = [[red(c) for c in P] for P in P6]
