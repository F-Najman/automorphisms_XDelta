K.<z> = CyclotomicField(12)
U = polygen(K,'U')
pb = U^4 + (-51/13*z^2 + 68/13)*U^3 + (1260/169*z^2 - 588/169)*U^2 + (-612/169*z^2 - 289/169)*U + 15/169*z^2 - 176/169
rts = [rr for rr,m in pb.roots()]
print("T-values:", rts, [x.minpoly() for x in rts])
S = set(rts)
for lam in set([x*y for x in rts for y in rts]):
    if all(lam/x in S for x in rts): print("T->lam/T, lam =", lam, lam.minpoly())
# general Mobius involutions/automorphisms of the 4-set in T commuting with nothing: list all Mobius maps of T-line preserving set and fixing {0,inf} setwise
