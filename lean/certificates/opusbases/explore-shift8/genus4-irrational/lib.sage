# shared helpers
def setup(N, Y=None):
    Dsq = {38:-3, 44:-2, 61:-1}[N]
    Q, C, qs = load("can_%d"%N)
    ops = load("ops_%d"%N)
    if Y is None: Y = load("split0_%d"%N)[0]
    K = Y.base_ring()
    Rtw = PolynomialRing(K,'t,w'); t,w = Rtw.gens()
    Yi = Y.inverse()
    p = vector(Rtw,[1,t,w,t*w])
    Xp = Yi*p
    F = C(*Xp)
    assert Q(*Xp) == 0
    F = F/F.content() if hasattr(F,'content') else F
    return dict(N=N,K=K,Q=Q,C=C,ops=ops,Y=Y,Rtw=Rtw,t=t,w=w,F=F)
def mobius_of(D, A):
    # action of point map X->A X on (t,w)
    Y = D['Y']; K = D['K']; t=D['t']; w=D['w']
    M = Y*A.change_ring(K)*Y.inverse()
    p = vector(D['Rtw'],[1,t,w,t*w])
    Mp = M*p
    Fr = D['Rtw'].fraction_field()
    tn = Fr(Mp[1])/Fr(Mp[0]); wn = Fr(Mp[2])/Fr(Mp[0])
    return tn, wn
