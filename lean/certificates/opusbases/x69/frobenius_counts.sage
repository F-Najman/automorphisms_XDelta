cands=[4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,80,84,96,108,112,120,144,180,216,240,288,504]
S=CuspForms(Gamma0(69),2)
R.<x>=QQ[]
for p in [11,13,17,19,29,31,37,41,43,47,53,59,61]:
    T=S.hecke_matrix(p); cp=R(T.charpoly()); mp=R(T.minpoly())
    n=p+1-T.trace()
    ok=[c for c in cands if (n*(p-1))%c==0 and c%p!=0]
    # root-of-unity check on Frobenius eigenvalue ratios
    K=mp.splitting_field('a'); ev=[r for r,_ in mp.change_ring(K).roots()]
    fr=[]
    for a in ev:
        L.<t>=K[]
        fr+= [r for r,_ in (t^2-a*t+p).roots(K.extension(t^2-a*t+p,'b') if (t^2-a*t+p).is_irreducible() else K)] if False else []
    print(p,"minpoly",mp.factor(),"tr",T.trace(),"n",n,"n(p-1)",n*(p-1),"cands",ok)
