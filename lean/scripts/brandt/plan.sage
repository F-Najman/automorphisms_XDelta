# For every outstanding level N with a prime-level Brandt certificate: M, k, l, h, Sturm bound,
# the largest norm needed, and the box sizes from the adjugate bound |v_i|^2 <= H_ii * 2T / p.
import json
outstanding = [201,202,205,211,217,218,219,221,223,226,229,233,237,241,244,247,250,257,259,265,
               269,271,274,277,281,283,289,292,293,298,301,307,313,314,317,331,337,349,353,438]
def choose(N):
    best = None
    for M in divisors(N):
        if not M.is_prime(): continue
        k = len(divisors(N // M))
        for l in primes(2, 14):
            if N % l == 0: continue
            S = ModularSymbols(M, 2, sign=1).cuspidal_subspace()
            tr = (S.hecke_matrix(l)^2).trace()
            if k * tr > (l + 1)^2:
                c = (BrandtModule(M).dimension(), M, k, l, tr)
                if best is None or c < best: best = c
            break
    return best
rows = []
for N in outstanding:
    b = choose(N)
    if b is None:
        print(N, "no prime-level certificate"); continue
    h, M, k, l, tr = b
    bound = ceil(Gamma0(M).index() / 6)
    T = l * bound + 2 * k * h          # rough: Hecke check plus room for independence degrees
    B = BrandtModule(M)
    boxes = []
    for I in B.right_ideals():
        e = I.basis(); nI = I.norm()
        G = matrix(ZZ, matrix(QQ, 4, 4, lambda i, j: (e[i] * e[j].conjugate()).reduced_trace() / nI))
        G = G.LLL_gram().transpose() * G * G.LLL_gram()
        H = M * G.inverse()
        Bi = [floor(sqrt(H[i,i] * 2 * T / M)) for i in range(4)]
        boxes.append(prod(2*b + 1 for b in Bi))
    rows.append([int(x) for x in (N, M, k, l, h, bound, T, max(boxes), sum(boxes))])
    print(N, "M", M, "k", k, "l", l, "h", h, "bound", bound, "T", T, "max box", max(boxes), "total box", sum(boxes))
json.dump(rows, open("plan.json", "w"))
