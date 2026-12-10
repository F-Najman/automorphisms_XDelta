"""Exact Sage/PARI verification of Table 8.11's canonical quadrics for X_0(63).

Run with sage -python verify_level63_base_model.py.
"""
from sage.all import CuspForms, QQ, PolynomialRing, matrix, pari


def verify():
    level = 63
    index = level * (3 + 1) * (7 + 1) // (3 * 7)
    bound = 4 * index // 12
    precision = bound + 1
    assert index == 96 and bound == 32

    forms = CuspForms(level, 2)
    assert forms.dimension() == 5
    sage_rows = matrix(QQ, [list(f.padded_list(precision))
                            for f in forms.q_expansion_basis(precision)])
    pari_space = pari.mfinit([level, 2], 1)
    pari_rows = matrix(QQ, [list(pari.mfcoefs(f, bound))
                            for f in pari.mfbasis(pari_space)])
    echelon = sage_rows.echelon_form()
    assert pari_rows.echelon_form() == echelon
    assert echelon.rank() == 5

    # The published coordinates use 2q^5 as the last leading coefficient.
    normalized = [list(row) for row in echelon]
    normalized[4] = [2 * coefficient for coefficient in normalized[4]]
    assert all(coefficient.denominator() == 1
               for row in normalized for coefficient in row)
    power = PolynomialRing(QQ, "q")
    q = power.gen()
    columns = [power(row) for row in normalized]
    u, v, w, y, z = columns
    assert all(f % q**precision == 0 for f in
               [u*w-v*v+v*z-w*y-z*z, u*y-v*w-w*z, u*z-v*y-w*w])
    products = [a*b for i, a in enumerate(columns) for b in columns[i:]]
    product_jet = matrix(QQ, [[f[k] for k in range(precision)] for f in products])
    assert product_jet.rank() == 12

    polynomial = PolynomialRing(QQ, "x", 5)
    u, v, w, y, z = polynomial.gens()
    quadrics = [u*w-v*v+v*z-w*y-z*z, u*y-v*w-w*z, u*z-v*y-w*w]
    ideal = polynomial.ideal(quadrics)
    jacobian = matrix(polynomial, [[f.derivative(t) for t in polynomial.gens()]
                                   for f in quadrics])
    singular = polynomial.ideal(quadrics + list(jacobian.minors(3)))
    assert ideal.dimension() == 2
    hilbert = ideal.hilbert_polynomial()
    assert hilbert.degree() == 1 and hilbert[1] == 8 and hilbert[0] == -4
    assert singular.radical() == polynomial.ideal(polynomial.gens())
    print("Sage and PARI bases agree through q^32")
    print("The three quadrics vanish and exhaust the quadratic relation space")
    print("The explicit intersection is smooth of degree 8 and genus 5")
    return [[int(value) for value in row] for row in normalized]


if __name__ == "__main__":
    for jet in verify():
        print(jet)
