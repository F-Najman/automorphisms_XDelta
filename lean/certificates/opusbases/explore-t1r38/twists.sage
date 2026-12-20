# Isogeny classes of conductor dividing 120 and quadratic-twist relations (j-invariants up to isogeny).
from itertools import combinations
cls = {}
for N in divisors(120):
    for E in cremona_curves([N]) if False else []:
        pass
db = CremonaDatabase()
for N in divisors(120):
    if N < 11: continue
    for iso in db.isogeny_classes(N):
        E = EllipticCurve(iso[0][0])
        lab = E.label()[:-1]
        cls[lab] = E
print("isogeny classes:", sorted(cls))
print("new dims check: sum of mult =", sum(sigma(120 // int(''.join(c for c in l if c.isdigit())), 0) for l in cls))
for a, b in combinations(sorted(cls), 2):
    Ea, Eb = cls[a], cls[b]
    js = set(F.j_invariant() for F in Ea.isogeny_class())
    jt = set(F.j_invariant() for F in Eb.isogeny_class())
    if js & jt:
        print("TWIST-RELATED (same j in isogeny classes):", a, b)
for l, E in sorted(cls.items()):
    print(l, "a_p p=7..31:", [E.ap(p) for p in prime_range(7, 32)], "CM:", E.has_cm())
