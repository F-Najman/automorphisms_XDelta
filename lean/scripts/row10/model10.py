from sage.all import *
N=32; Delta={1,15,17,31}
K=QuadraticField(2,'s2'); s2=K.gen()
s32=4*s2
def inG(M):
    # M over K, check integer entries & congruence, up to sign
    for sgn in (1,-1):
        L=[sgn*x for x in M.list()]
        if all(x in ZZ for x in L):
            a,b,c,d=[ZZ(x) for x in L]
            if a*d-b*c==1 and c%32==0 and d%32 in Delta: return True
    return False
def eqG(A,B): return inG(A.inverse()*B)
W=matrix(K,[[0,-1],[32,0]])/s32
t=matrix(K,[[1,1/2],[0,1]])
C4=matrix(K,[[5,-1],[16,-3]])
r=W*t
I=identity_matrix(K,2)
print("W^2",inG(W*W),"t^2",inG(t*t),"r^8",inG(r**8),"r^4",inG(r**4),"C4^4",inG(C4**4),"C4^2",inG(C4**2))
print("r=",r, "r^2=",r**2)
for k in range(8):
    s3=r**k*C4
    print(k,"s3^2",inG(s3*s3),"comm c1",eqG(s3*W,W*s3),"conj r3",eqG(s3*r*s3.inverse(),r**3), "trace",s3.trace())
print("-----")
s3=r*C4; s7=W
def S(u): return {1:I,3:s3,5:s3*s7,7:s7}[u]
def ident(Mx):
    for a in range(8):
        for u in (1,3,5,7):
            if eqG(r**a*S(u),Mx): return (a,u)
E2=matrix(K,[[16,-3],[96,-16]])/s32
print("W",ident(W),"t",ident(t),"C4",ident(C4),"E2",ident(E2), "C4^2", ident(C4**2))
print("s5^2", inG((s3*s7)**2), "s5 r s5^-1 = r^5", eqG(s3*s7*r*(s3*s7).inverse(), r**5))
# search trace-0 reps in class of (0,3): all g*(E2)*g^-1
import itertools
els=[(a,u,r**a*S(u)) for a in range(8) for u in (1,3,5,7)]
for (a,u,g) in els:
    Mx=g*E2*g.inverse()
    print((a,u), ident(Mx), (Mx*s32).list())
print("r C4 =", (r*C4*s32).list(), " /s32")
print("gamma = (rC4)^-1 E2:", ((r*C4).inverse()*E2).list())
