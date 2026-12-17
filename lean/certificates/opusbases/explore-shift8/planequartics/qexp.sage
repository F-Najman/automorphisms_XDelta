data = {34: [(1,1,0), (1,1,-2), (1,-3,0)], 43: [(1,-2,-2), (1,0,0), (0,1,-1)], 45: [(1,-1,2), (1,1,0), (1,-1,-4)],
        57: [(1,-2,-1,2,-3), (1,0,1,-2,3), (1,0,1,0,-1), (0,1,0,-1,-1), (1,0,-5,-2,3)]}
for N, vecs in data.items():
    B = [f.q_expansion(12) for f in CuspForms(Gamma0(N), 2).basis()]
    for i, v in enumerate(vecs):
        print(N, "x%d =" % i, sum(c*b for c, b in zip(v, B)))
