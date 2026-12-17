for N in [38,44,61]:
    g,G,Mt = load("finalmodel_%d"%N)
    F,ft,fw,Y,H,acts = load("final_%d"%N)
    K = ft.base_ring(); sig = K.automorphisms()[1]
    a,b,c,d = [sig(x) for x in Mt.list()]
    a,b = -a,-b   # w = -(conj a u + conj b)/(conj c u + conj d)
    R.<u> = K[]
    chk = sum(fw[i]*(a*u+b)^i*(c*u+d)^(12-i) for i in range(13))
    r = chk.leading_coefficient()/g.leading_coefficient()
    print(N, "w-branch polynomial in u' with w = -conj(M)(u'):  proportional to same g:", chk.list()==[r*x for x in g.list()])
