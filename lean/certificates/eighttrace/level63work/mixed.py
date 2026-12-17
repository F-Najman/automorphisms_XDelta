"""Numerical search for the other two level-63 masks, using mixed rows.

Run with Sage's Python. Pass a mask in hex to print candidate Lean data.
Use --check to compare with the tables in SectionEightEisen63C and D.
The proofs of the boundary conditions and matrix identities are in Lean.
"""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import sys

from sage.all import GammaH, ModularSymbols, PolynomialRing, PowerSeriesRing, QQ, ZZ, divisors, matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from level63_candidates import MASKS, hecke
from prime import mat, qrows, vec

N = 63
BOUND = 48


def beta(k):
    return N - 2 * (k % N) if k % N else 0


def products(g):
    orbit = [pow(g, k, N) for k in range(6)]
    assert orbit[3] == 55  # -1 mod 7 and 1 mod 9
    indices = [i for i in range(1, N) if gcd(i, N) in (1, 7)]
    power = PowerSeriesRing(ZZ, "q")
    poly = PolynomialRing(ZZ, "t")
    modulus = poly.gen()**N - 1
    series, boundary = {}, {}
    for i in indices:
        coeff = [beta(i)]
        for n in range(1, 2 * BOUND + 1):
            coeff.append(2 * N * sum(int(d % N == i) - int(-d % N == i) for d in divisors(n)))
        series[i] = power(coeff)
        # Push the beta coefficients forward under multiplication by i.
        # This also makes sense for the six indices of gcd 7.
        b = [0] * N
        for r in range(N):
            b[i*r % N] += beta(r)
        boundary[i] = poly(b)

    def signed(i):
        return min(i % N, -i % N)

    def canonical(i, j):
        if gcd(i, N) == 7:
            i, j = j, i
        pairs = [(signed(h*i), signed(h*j)) for h in orbit]
        if gcd(j, N) == 1:
            pairs = [tuple(sorted(p)) for p in pairs]
        return min(pairs)

    reps = sorted({canonical(i, j) for i, j in combinations_with_replacement(indices, 2)
                   if i < 32 and j < 32 and (i % 7 or j % 7)})
    blocks = [[(i*h % N, j*h % N) for h in orbit] for i, j in reps]

    def totals(f):
        return matrix(ZZ, [[sum(col) for col in zip(*(f(i, j) for i, j in block))]
                           for block in blocks])

    def cusp(i, j):
        c = boundary[i] * boundary[j] % modulus
        return ([beta(k*i) * beta(k*j) for k in range(1, 32)] +
                [c[k] for k in range(32)])

    # For gcd(c,63) = 7 a mixed term has a cotangent contribution.
    # The second index is fixed by 55 and the first changes sign mod 7.
    for block in blocks:
        if block[0][1] % 7 == 0:
            for (i, j), (u, v) in zip(block[:3], block[3:]):
                assert (u + i) % 7 == 0 and j == v
    C = totals(cusp)

    def product(i, j, a=1):
        return (series[a*i % N] * series[a*j % N]).padded_list(2 * BOUND + 1)

    Q = totals(product)
    Y = totals(lambda i, j: product(i, j, 32))
    rows = C.augment(Q).pivot_rows()
    K = C[rows, :].left_kernel().basis_matrix()
    return [p for k in rows for p in blocks[k]], K, K * Q[rows, :], Y[rows, :]


def candidate(mask, emit):
    H = [i for i in range(N) if mask >> i & 1]
    g = next(g for g in H if {s * pow(g, j, N) % N
                              for s in (-1, 1) for j in range(6)} == set(H))
    pairs, K, Q, Y = products(g)
    S = Q.saturation().change_ring(QQ)
    d = S.nrows()
    J = S.pivots()
    assert max(J) <= BOUND
    weights = S[:, J] * Q[:, J].change_ring(QQ).inverse() * K
    c = weights.denominator()
    inv = S[:, J].inverse()
    image = weights * Y
    T = hecke(S, image, BOUND)
    diamond = image[:, J] * inv
    t = T[:, J] * inv
    assert image == diamond * S and T == t * S[:, :BOUND+1]
    A, D = t.transpose(), diamond.inverse().transpose()
    W = inv.denominator() * inv.transpose()
    pivot = c * inv.denominator()
    assert S.denominator() == A.denominator() == D.denominator() == W.denominator() == 1
    assert W * (c*S[:, J]).transpose() == pivot * matrix.identity(ZZ, d)

    M = ModularSymbols(GammaH(N, H), 2, sign=1).cuspidal_subspace()
    U, V = M.hecke_matrix(2), M.diamond_bracket_matrix(2)
    assert M.dimension() == d and A.charpoly() == U.charpoly()
    assert (D*A*A).charpoly() == (V.inverse()*U*U).charpoly()
    print(f"-- {hex(mask)}  generator {g}  dimension {d}  pairs {len(pairs)}"
          f"  pivot {pivot}  candidate trace {(D*A*A).trace()}")
    if emit:
        rows = [[c*w for w in row for _ in range(6)] for row in weights]
        print(f"def e : Fin {len(pairs)} → Arithmetic63.Pair :=\n  {vec(pairs)}")
        print(f"def w : Fin {d} → Fin {len(pairs)} → ℤ :=\n  {mat(rows)}")
        print(f"def qTable : Fin {d} → List ℤ :=\n  {qrows(c*S)}")
        print(f"def q (i : Fin {d}) (n : ℕ) : ℤ := (qTable i).getD n 0")
        print(f"def degrees : Fin {d} → ℕ := {vec(J)}")
        for name, value in [("A", A), ("D", D), ("W", W)]:
            print(f"def {name} : Matrix (Fin {d}) (Fin {d}) ℤ :=\n  {mat(value)}")


def check_table(mask):
    tag = {0x40840a0420502102: "C", 0x40a05020040a0502: "D"}[mask]
    path = (Path(__file__).resolve().parents[3] / "companions/gonality"
            / f"SectionEightEisen63{tag}.lean")
    output = StringIO()
    with redirect_stdout(output):
        candidate(mask, True)
    summary, tables = output.getvalue().split("\n", 1)
    source = path.read_text()
    actual = source[source.index("def e :"):source.index("\ntheorem degree_bound")]
    if actual != tables:
        raise ValueError(f"{path.name} differs from regenerated tables")
    print(f"{path.name} matches {summary}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("mask", nargs="?", type=lambda s: int(s, 0), choices=MASKS[2:])
    args = parser.parse_args()
    for mask in MASKS[2:] if args.mask is None else [args.mask]:
        if args.check:
            check_table(mask)
        else:
            candidate(mask, args.mask is not None)
