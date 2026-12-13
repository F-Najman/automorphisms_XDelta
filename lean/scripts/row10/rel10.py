exec(open('model10.py').read().split('print("W^2"')[0])
E2=matrix(K,[[16,-3],[96,-16]])/s32
c1=W; c3=t; c4=C4; c2=E2; r=c1*c3
print("c1^2",inG(c1*c1),"c3^2",inG(c3*c3),"c2^2",inG(c2*c2),"r^8",inG(r**8),"r^4",inG(r**4))
print("c2c1=c1c2",eqG(c2*c1,c1*c2),"c2 r = r^3 c2",eqG(c2*r,r**3*c2),"c4=r^-1c2",eqG(c4,r.inverse()*c2))
for nm,(A_,B_) in {"c2c1,c1c2":(c2*c1,c1*c2),"c2r,r3c2":(c2*r,r**3*c2),"c4,r^-1c2":(c4,r.inverse()*c2)}.items():
    print(nm, A_.list(), B_.list(), (A_.inverse()*B_).list())
print("r^2",(r**2).list(),"r^3",(r**3).list(),"r^4",(r**4).list(),"r^8",(r**8).list())
print("c2^2",(c2*c2).list())
g4=matrix(K,[[1,0],[4,1]]); print("g4^-1 C4 g4",(g4.inverse()*C4*g4).list())
