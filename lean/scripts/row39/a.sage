px,py,pt=load('g128.sobj')
G=PermutationGroup([px,py]); x=G(px); y=G(py); t=G(pt)
gg=libgap(G); X=libgap(x);Y=libgap(y);T=libgap(t);Z=(X*Y)**-1
print("Z==T^-1", Z==T**-1, "Y==X*T", Y==X*T)
for name,w in [("t",T),("t2",T**2),("t4",T**4),("y",Y),("y2",Y**2),("x",X)]:
    print(name, "order",w.Order(),"|C_G|", gg.Centralizer(w).Size(), "|N_G<w>|", gg.Normalizer(libgap.Group(w)).Size())
print("center", gg.Center().Size(), gg.Center().StructureDescription())
print("y2==t4", Y**2==T**4, "y2 conj t4", libgap.IsConjugate(gg,Y**2,T**4))
print(gg.StructureDescription(), gg.IdGroup())
print("core of <t>", gg.Core(libgap.Group(T)).Size())
print("derived", gg.DerivedSubgroup().Size(), gg.DerivedSeries().List(lambda s: s.Size()))
# commutators
def comm(a,b): return a**-1*b**-1*a*b
print("[x,t2] order",comm(X,T**2).Order(), "[x,t4]", comm(X,T**4).Order(), "[x,y2]",comm(X,Y**2).Order(),"[t,y2]",comm(T,Y**2).Order(), "[t,y]", comm(T,Y).Order())
