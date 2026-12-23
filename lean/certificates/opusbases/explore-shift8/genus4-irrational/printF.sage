import sys
N = int(sys.argv[1])
F,ft,fw,Y,H,acts = load("final_%d"%N)
K = ft.base_ring(); s = K.gen()
Rtw = F.parent(); t,w = Rtw.gens()
OK = K.ring_of_integers()
# divide by content ideal generator if principal
cont = K.ideal(F.coefficients())
print("content ideal:", cont, " norm", cont.norm())
if cont.is_principal():
    gen = cont.gens_reduced()[0]
    F2 = F/gen
else:
    F2 = F
if N==38:
    print("omega = (s-1)/2;  F/content in terms of omega:")
    L.<om> = CyclotomicField(3)
    phi = K.hom([2*om+1])
    print(F2.map_coefficients(phi))
else:
    print(F2)
with open("F_%d.txt"%N,"w") as fh:
    fh.write("# N=%d, K=Q(s), s^2=%s; t=Y1/Y0, w=Y2/Y0\n"%(N, s^2))
    fh.write("F = %s\n"%F2)
    fh.write("disc_w F (t-branch) = %s\n"%ft)
    fh.write("disc_t F (w-branch) = %s\n"%fw)
