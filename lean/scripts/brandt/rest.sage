for N in [217, 221, 247, 259, 250, 289]:
    out = []
    for M in divisors(N):
        if M < 11: continue
        S = ModularSymbols(M, 2, sign=1).cuspidal_subspace()
        if S.dimension() == 0: continue
        for Snew in [S.new_subspace()]:
            k = len(divisors(N // M))
            for l in primes(2, 30):
                if N % l == 0: continue
                tr = (Snew.hecke_matrix(l)^2).trace()
                if k * tr > (l + 1)^2: out.append((M, l, k, tr, Snew.dimension()))
    print(N, out[:6])
