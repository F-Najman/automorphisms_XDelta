"""Reproduce the X₀(69) branch and spectral certificates with sage -python.

Each comparison reads the companion Lean files. No output from this script
is used as an input to the Lean proofs.
"""

from pathlib import Path
from sage.all import GF, QQ, PolynomialRing, divisors, euler_phi, lcm, matrix, primes, vector


PORT = Path(__file__).resolve().parents[3] / "companions/ogg-port"


def check(proof, fragment):
    def compact(t):
        return "".join(t.split())

    source = (PORT / f"Check69{proof}.lean").read_text()
    if compact(fragment) not in compact(source):
        raise ValueError(f"{fragment} missing in Check69{proof}.lean")


def quartic(x, y):
    return x**4 - 2*x**3*y - 5*x**2*y**2 + 6*x*y**3 - 3*y**4


def sextic(x, y):
    return x**6 + 4*x**5*y + 6*x**4*y**2 + 2*x**3*y**3 - 3*x**2*y**4 + 2*x*y**5 + 5*y**6


def separable():
    X = PolynomialRing(QQ, "X").gen()
    A, B = quartic(X, 1), sextic(X, 1)
    for name, f in [("A", A), ("B", B), ("AB", A*B)]:
        g, u, v = f.xgcd(f.derivative())
        assert g == 1
        m = lcm(u.denominator(), v.denominator())
        check("Squares", f"apply sep (U := {m*u}) (V := {m*v}) (by decide : {m} ≠ 0)")
        print(f"Separable {name}, Bezout constant {m}")


def pencil():
    # Flatten the degree-eight multiples of the evaluation equations into
    # a matrix and express the fourth power of the determinant in its span.
    a, b, c = PolynomialRing(QQ, names="a,b,c", order="degrevlex").gens()
    relations = []
    points = [0, 1, -1, 2, -2, 3]
    for f, d in [(quartic, 4), (sextic, 6)]:
        relations.extend(f(a*i+b, c*i-a) - f(a, c)*f(i, 1) for i in points[:d])

    def monomials(n):
        return [a**i*b**j*c**(n-i-j) for i in range(n+1) for j in range(n-i+1)]

    cols = monomials(8)
    rows = [(k, m) for k, f in enumerate(relations) for m in monomials(8-f.degree())]

    def coefficients(f):
        return [f.monomial_coefficient(z) for z in cols]

    M = matrix(QQ, [coefficients(relations[k]*m) for k, m in rows])
    D = (a**2 + b*c)**4
    sol = M.solve_left(vector(QQ, coefficients(D)))
    den = sol.denominator()
    mult = [sum(den*sol[r]*m for r, (k, m) in enumerate(rows) if k == j)
            for j in range(len(relations))]
    assert sum(m*f for m, f in zip(mult, relations)) == den*D
    check("Pencil", f"have key : ({den} : ℂ) * (a^2 + b*c)^4 = 0")
    for k, m in enumerate(mult):
        if m:
            d, j = (4, k) if k < 4 else (6, k-4)
            check("Pencil", f"have e{k} := h{d} ({points[j]}) 1")
            check("Pencil", f"({m}) * e{k}")
    print(f"Degree-eight identity, determinant multiplier {den}")


def spectra():
    for p, aa, bb in [(17, [4, 3, 3, -5, -5], [0, 1, -1, 1, -1]),
                      (41, [2, 1, 1, -2, -2], [0, 2, -2, 4, -4])]:
        check("SpectrumData", f"def a{p} : I → ℤ := !{aa}")
        check("SpectrumData", f"def b{p} : I → ℤ := !{bb}")
        for q in primes(11, 500):
            if q == p or not GF(q)(5).is_square():
                continue
            if any(4 % n for n in divisors(q-1) if euler_phi(n) <= 8):
                continue
            r = GF(q)(5).sqrt()
            s = [a + b*r for a, b in zip(aa, bb)]
            if any(not (t**2 - 4*p).is_square() for t in s):
                continue
            x = [(t - (t**2 - 4*p).sqrt()) / 2 for t in s]
            y = [(t + (t**2 - 4*p).sqrt()) / 2 for t in s]
            if len(set(w**4 for w in x+y)) < 10:
                continue
            check("SpectrumData", f"(Int.castRingHom (ZMod {q}))) := "
                  f"good_norm {p} a{p} b{p} {r} (by decide) swap !{x} !{y}")
            print(f"p = {p}, q = {q}, sqrt(5) = {r}, x = {x}, y = {y}")
            break
        else:
            raise ValueError(f"No split prime for {p} below 500")


if __name__ == "__main__":
    separable()
    pencil()
    spectra()
