"""Cross-check the Hecke data and candidate orders directly with Sage.

Run with sage -python. The Lean proof does not read the output.
"""

from sage.all import CuspForms, Gamma0, ZZ, divisors, euler_phi, gcd

space = CuspForms(Gamma0(120), 2)
assert space.dimension() == 17
candidates = [32, 64, 96, 128, 160, 192, 256, 288, 320, 384, 480, 576, 640, 768, 1344]
survivors = set(candidates)
bounds = []
for p, k, count, eigen in [
    (127, 6, 144, {20: 3, 2: 4, -4: 1, -8: 7, -12: 2}),
    (149, 4, 112, {22: 4, 14: 2, -6: 8, -10: 3}),
]:
    T = space.hecke_matrix(p)
    assert dict(T.charpoly().roots(ZZ)) == eigen
    assert T.minpoly().degree() == len(eigen)
    assert p+1-T.trace() == count
    assert all(4*p != a*a for a in eigen)
    assert all(k % n == 0 for n in divisors(p-1) if euler_phi(n) <= 4)
    powers = [pow(a, k, p) for a in eigen]
    assert 0 not in powers and len(set(powers)) == len(eigen)
    assert all(n % p for n in candidates)
    bound = count*(p-1)
    bounds.append(bound)
    possible = [n for n in candidates if bound % n == 0]
    print(f"p = {p}, trace = {T.trace()}, count = {count}, bound = {bound}")
    print(f"Traces {list(eigen)} have powers {powers} at exponent {k}")
    print(f"Possible orders {possible}")
    survivors.intersection_update(possible)
assert gcd(bounds) == 224
assert survivors == {32}
print(f"Common divisibility bound {gcd(bounds)}, surviving order {min(survivors)}")
