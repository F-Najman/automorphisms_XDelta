from fractions import Fraction as F
import itertools
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def inv(A): return [[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
def T(k): return [[F(1),F(k,8)],[F(0),F(1)]]
def U(l): return [[F(1),F(0)],[F(-16*l),F(1)]]
C=[[F(-1),F(-1,8)],[F(16),F(1)]]
def inK(A):
    if any(x.denominator!=1 for r in A for x in r): return False
    return A[1][0]%128==0 and (A[1][1]%16) in (1,7,9,15)
def why(A):
    if any(x.denominator!=1 for r in A for x in r): return "nonint %s"%A
    if A[1][0]%128!=0: return "c=%s"%A[1][0]
    if (A[1][1]%16) not in (1,7,9,15): return "d=%s"%A[1][1]
    return "IN"
def prod(*L):
    R=[[F(1),F(0)],[F(0),F(1)]]
    for A in L: R=mul(R,A)
    return R
def comm(a,b): return prod(a,b,inv(a),inv(b))
print("[U,T4] in K", inK(comm(U(1),T(4))), comm(U(1),T(4)))
els=[prod(T(i),U(j)) for i in range(8) for j in range(8)]
ok=all(not inK(mul(inv(els[a]),els[b])) for a in range(64) for b in range(64) if a!=b)
print("64 distinct",ok)
for name,e in [("U(-1)T(1)",prod(U(-1),T(1))),("U(1)T(1)",prod(U(1),T(1))),("U7T1",prod(U(7),T(1))),("C",C)]:
    print(name, [ (i,j) for i in range(8) for j in range(8) if inK(mul(inv(prod(T(i),U(j))),e))])
# conjugates of C
cands={"T%d"%k:T(k) for k in range(8)}
cands.update({"U%d"%k:U(k) for k in range(1,8)})
cands.update({"T%dU%d"%(k,l):prod(T(k),U(l)) for k in range(1,8) for l in range(1,8)})
def conj(g): return prod(g,C,inv(g))
classes=[]
for n,g in cands.items():
    c=conj(g)
    for cl in classes:
        if inK(mul(inv(cl[0][1]),c)): cl.append((n,c)); break
    else: classes.append([(n,c)])
print(len(classes))
for cl in classes: print([n for n,_ in cl][:12])
# does C commute with: 
for n in ["T1","T2","T3","T4","U1","U2","U4"]:
    print(n, why(comm(cands[n],C)))
