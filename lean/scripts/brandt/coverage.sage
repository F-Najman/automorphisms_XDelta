# For each outstanding level N, look for a squarefree M | N, M = p*m (p prime, gcd(p,m)=1),
# and a prime l not dividing N, such that k * tr(T_l^2 | S_2^{p-new}(Gamma0(M))) > (l+1)^2,
# where k = number of divisors of N/M (degeneracy images). The p-new cusp space is the
# cuspidal part of the Brandt module B(p, m).
outstanding = [201,202,205,211,217,218,219,221,223,226,229,233,237,241,244,247,250,257,259,265,
               269,271,274,277,281,283,289,292,293,298,301,307,313,314,317,331,337,349,353,438]
def pnew_trace(p, m, l):
    # the p-new cusp space of level p*m, which the Brandt module B(p, m) realizes
    S = ModularSymbols(p*m, 2, sign=1).cuspidal_subspace().new_subspace(p)
    T = S.hecke_matrix(l)
    return (T*T).trace(), S.dimension(), BrandtModule(p, m).dimension()
res = {}
for N in outstanding:
    best = None
    for M in divisors(N):
        if M == 1 or not M.is_squarefree(): continue
        k = len(divisors(N // M))
        for p in prime_divisors(M):
            m = M // p
            for l in primes(2, 14):
                if N % l == 0: continue
                tr, s, h = pnew_trace(p, m, l)
                if k * tr > (l + 1)**2:
                    cand = (h, M, p, m, k, l, tr, s)
                    if best is None or cand < best: best = cand
                break   # smallest admissible l only
    res[N] = best
    print(N, best if best else "NONE")
print("covered", sum(1 for v in res.values() if v), "of", len(outstanding))
