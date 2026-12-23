"""Build the numerical certificates for the odd composite levels at 2.

Run with Sage's Python. Use --check for a read-only comparison. The
matrices act on columns. Compare characteristic polynomials with modular
symbols independently before producing Lean input.
"""

import argparse
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
from string import Template
import sys

from sage.all import GammaH, ModularSymbols, PolynomialRing, PowerSeriesRing, QQ, ZZ, divisors, matrix

HERE = Path(__file__).resolve().parent
DEST = HERE.parents[2] / "companions/gonality"
sys.path.insert(0, str(HERE.parent))
from level63_candidates import hecke
from prime import mat, qrows, vec

# level, gcd of the nonunit indices, mask, signed generator
CASES = {
    "33": (33, 11, 0x100800402, 10),
    "35A": (35, 5, 0x428402142, 8),
    "35B": (35, 5, 0x4A5090A52, 4),
    "39A": (39, 13, 0x4482004122, 5),
    "39B": (39, 13, 0x4822C34412, 4),
    "45": (45, 5, 0x1020140A0102, 8),
    "57A": (57, 3, 0x106402084100982, 11),
    "57B": (57, 3, 0x1A60A0132014196, 4),
}


def products(N, p, g, length, bound):
    def beta(k):
        return N - 2 * (k % N) if k % N else 0

    orbit = [pow(g, k, N) for k in range(length)]
    half = length // 2
    if length % 2 == 0:
        assert (orbit[half] + 1) % p == 0 and (orbit[half] - 1) % (N // p) == 0
    indices = [i for i in range(1, N) if gcd(i, N) in (1, p)]
    power = PowerSeriesRing(ZZ, "q")
    poly = PolynomialRing(ZZ, "t")
    modulus = poly.gen()**N - 1
    series, boundary = {}, {}
    for i in indices:
        coeff = [beta(i)]
        for n in range(1, 2 * bound + 1):
            coeff.append(2 * N * sum(int(d % N == i) - int(-d % N == i) for d in divisors(n)))
        series[i] = power(coeff)
        # Push the beta coefficients forward under multiplication by i.
        # This also makes sense for the indices of gcd p.
        b = [0] * N
        for r in range(N):
            b[i*r % N] += beta(r)
        boundary[i] = poly(b)

    def signed(i):
        return min(i % N, -i % N)

    def canonical(i, j):
        if gcd(i, N) == p:
            i, j = j, i
        pairs = [(signed(h*i), signed(h*j)) for h in orbit]
        if gcd(j, N) == 1:
            pairs = [tuple(sorted(pair)) for pair in pairs]
        return min(pairs)

    reps = sorted({canonical(i, j) for i, j in combinations_with_replacement(indices, 2)
                   if i < (N + 1) // 2 and j < (N + 1) // 2 and (i % p or j % p)})
    if length % 2:
        # At 57 the order-nine signed orbit has no half-turn. Align
        # nonunit second indices and choose the first index to be 1 mod 3.
        assert N == 57 and p == 3 and length == 9
        reps = sorted([(i, j) for i, j in reps if j % p] +
                      [(i, p) for i in indices if i % p == 1])
    blocks = [[(i*h % N, j*h % N) for h in orbit] for i, j in reps]

    def totals(f):
        return matrix(ZZ, [[sum(col) for col in zip(*(f(i, j) for i, j in block))]
                           for block in blocks])

    def cusp(i, j):
        c = boundary[i] * boundary[j] % modulus
        extra = [int(j % p == 0)] if length % 2 else []
        return (extra + [beta(k*i) * beta(k*j) for k in range(1, (N + 1) // 2)] +
                [c[k] for k in range((N + 1) // 2)])

    # For gcd(c,N) = p a mixed term has a cotangent contribution.
    # The second index is fixed by the half turn and the first changes sign mod p.
    for block in blocks:
        if block[0][1] % p == 0:
            if length % 2:
                assert all(i % p == 1 for i, j in block)
                continue
            for (i, j), (u, v) in zip(block[:half], block[half:]):
                assert (u + i) % p == 0 and j == v
    C = totals(cusp)

    def product(i, j, a=1):
        return (series[a*i % N] * series[a*j % N]).padded_list(2 * bound + 1)

    Q = totals(product)
    Y = totals(lambda i, j: product(i, j, (N + 1) // 2))
    rows = C.augment(Q).pivot_rows()
    K = C[rows, :].left_kernel().basis_matrix()
    return [pair for k in rows for pair in blocks[k]], K, K * Q[rows, :], Y[rows, :]


def generate(tag):
    N, p, mask, g = CASES[tag]
    H = [i for i in range(N) if mask >> i & 1]
    length = len(H) // 2
    assert {sign * pow(g, j, N) % N for sign in (-1, 1) for j in range(length)} == set(H)
    group = GammaH(N, H)
    bound = int((group.index() + 5) // 6)
    pairs, K, Q, Y = products(N, p, g, length, bound)
    S = Q.saturation().change_ring(QQ)
    d = S.nrows()
    J = S.pivots()
    assert max(J) <= bound
    weights = S[:, J] * Q[:, J].change_ring(QQ).inverse() * K
    c = weights.denominator()
    inv = S[:, J].inverse()
    image = weights * Y
    T = hecke(S, image, bound)
    diamond = image[:, J] * inv
    t = T[:, J] * inv
    assert image == diamond * S and T == t * S[:, :bound+1]
    A, D = t.transpose(), diamond.inverse().transpose()
    W = inv.denominator() * inv.transpose()
    pivot = c * inv.denominator()
    assert S.denominator() == A.denominator() == D.denominator() == W.denominator() == 1
    assert W * (c*S[:, J]).transpose() == pivot * matrix.identity(ZZ, d)

    M = ModularSymbols(group, 2, sign=1).cuspidal_subspace()
    U, V = M.hecke_matrix(2), M.diamond_bracket_matrix(2)
    if N == 57:
        assert M.dimension() == d + 1
        assert A.charpoly().divides(U.charpoly())
        assert (D*A*A).charpoly().divides((V.inverse()*U*U).charpoly())
    else:
        assert M.dimension() == d and A.charpoly() == U.charpoly()
        assert (D*A*A).charpoly() == (V.inverse()*U*U).charpoly()

    trace = (D*A*A).trace()
    assert trace > 9
    rows = [[c*w for w in row for _ in range(length)] for row in weights]
    tables = [
        f"def e : Fin {len(pairs)} → Pair {N} :=\n  {vec(pairs)}",
        f"def w : Fin {d} → Fin {len(pairs)} → ℤ :=\n  {mat(rows)}",
        f"def qTable : Fin {d} → List ℤ :=\n  {qrows(c*S)}",
        f"def q (i : Fin {d}) (n : ℕ) : ℤ := (qTable i).getD n 0",
        f"def degrees : Fin {d} → ℕ := {vec(J)}",
    ]
    for name, value in [("A", A), ("D", D), ("W", W)]:
        tables.append(f"def {name} : Matrix (Fin {d}) (Fin {d}) ℤ :=\n  {mat(value)}")
    if N == 35:
        cm = "cm35 _ (neg_one_mem_maskSub valid) (by rw [genus]; decide)"
    else:
        factors = list(ZZ(N).factor())
        cm = (f"cm_checked valid (by decide) (by decide) {factors} {len(H)}"
              "\n    (by decide +kernel) (by decide +kernel)")
    extra = "import SectionEightMixed57Level\n" if N == 57 else ""
    if tag == "57B":
        extra += "import SectionEightMixedBalanced\n"
        cusp = ("exact Eisen.Paired.balanced_cusp Eisen.Paired.level57 rows aligned (balanced i)"
                "\n    (atInfinity i) (atZero i)")
    else:
        cusp = (f"exact Eisen.Paired.quad_cusp (partner := shift {length} {length//2}) "
                f"Eisen.Paired.level{N}\n"
                "    ⟨rows, involution, paired, pairedWeights i, atInfinity i, atZero i⟩")
    value = "fullTrace (maskSub _ valid) 2 (by decide)"
    if N == 57:
        trace_name, statement = "trace_bound", f"({trace} : ℝ) ≤ {value}"
        conclusion, strict = "h.1", "lt_of_lt_of_le (by norm_num) trace_bound"
    else:
        trace_name, statement = "trace_eq", f"{value} = {trace}"
        conclusion, strict = "h.2 (by rw [Eisen.dimension, genus])", "by rw [trace_eq]; norm_num"
    fields = dict(family="family" if N == 57 else "basis",
                  extra=extra, cusp=cusp, genus=M.dimension(), traceName=trace_name,
                  statement=statement, conclusion=conclusion, strict=strict,
                  tag=tag, bound=bound, cm=cm, N=N, p=p, mask=hex(mask),
                  d=d, g=g, r=length, s=len(pairs),
                  u=pow(g, length//2, N), half=length//2, back=length-1, tr=trace,
                  inv=pow(2, -1, N), pivot=pivot, limit=bound+1, count=2*bound+1,
                  top=2*bound, blocks=(N+4)//5, eb=bound//2+1, hb=bound//10+1,
                  db=bound//6+1, tables="\n".join(tables)+"\n")
    print(f"{tag}  {hex(mask)}  dim {d}  pairs {len(pairs)}  bound {bound}  pivot {pivot}  trace {trace}")
    for source, suffix in [("Data", ""), ("Expansion", "Expansion"), ("Result", "Result")]:
        text = (HERE / f"{source}.lean.in").read_text()
        if tag == "57B" and source == "Data":
            text = (text[:text.index("theorem involution")] +
                    (HERE / "Balanced.lean.in").read_text() + "\n" + text[text.index("theorem atInfinity"):])
        template = Template(text)
        yield DEST / f"SectionEightMixed{tag}{suffix}.lean", template.substitute(fields)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("tag", nargs="?", choices=CASES)
    args = parser.parse_args()
    for tag in [args.tag] if args.tag else CASES:
        for path, text in generate(tag):
            if args.check:
                if path.read_text() != text:
                    raise ValueError(f"{path.name} differs from regenerated file")
            else:
                if not path.exists() or path.read_text() != text:
                    path.write_text(text)
