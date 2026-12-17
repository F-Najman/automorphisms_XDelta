import sys
load("lib.sage")
N = int(sys.argv[1])
D = setup(N)
K = D['K']; t=D['t']; w=D['w']
g, M = load("ratbranch_%d"%N)
def tmat(fr):
    n = fr.numerator(); d = fr.denominator()
    return matrix(K,[[n.monomial_coefficient(t), n.constant_coefficient()],[d.monomial_coefficient(t), d.constant_coefficient()]])
for k,A in D['ops'].items():
    tn,wn = mobius_of(D,A)
    if tn.numerator().degree(w)>0 or tn.denominator().degree(w)>0: continue
    m = tmat(tn)
    mu = M*m*M.inverse()
    mu = mu/ [c for c in mu.list() if c!=0][0]
    print(k, "acts on u by", mu.list(), " rational:", all(c in QQ for c in mu.list()))
