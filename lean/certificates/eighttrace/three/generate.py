"""Build the numerical certificates for the even levels at 3.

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
from prime import mat, qrows, vec

# Level, subgroup mask, and generator modulo sign.
CASES = {
    "34": (34, 0x20228A202, 9),
    "26": (26, 0x2000002, 1),
    "38": (38, 0x2088000882, 7),
    "40A": (40, 0x8020000802, 11),
    "32": (32, 0x80000002, 1),
    "50": (50, 0x2080000000082, 7),
    "64": (64, 0x8002800280028002, 49),
    "28": (28, 0x8000002, 1),
    "40B": (40, 0x8280820282, 7),
    "44": (44, 0x80000A00002, 21),
    "56A": (56, 0x80828282828202, 17),
    "56B": (56, 0x800A002800A002, 13),
    "100": (100, 0x80A0280A0280A0280A0280A02, 9),
}


EXTRA = {"28": 7, "40B": 5, "44": 11, "56A": 7, "56B": 7, "100": 4}


def products(N, orbit, bound, p):
    # For even N we allow second indices of gcd 2. At a cusp
    # of gcd 2 the first beta sum vanishes by oddness.

    def beta(k):
        return N - 2 * (k % N) if k % N else 0

    indices = [i for i in range(1, N) if gcd(i, N) in (1, 2, p)]
    power = PowerSeriesRing(ZZ, "q")
    poly = PolynomialRing(ZZ, "t")
    modulus = poly.gen()**N - 1
    series, boundary = {}, {}
    for i in indices:
        coeff = [beta(i)]
        for n in range(1, 3 * bound + 1):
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
        if gcd(i, N) != 1:
            i, j = j, i
        pairs = [(signed(h*i), signed(h*j)) for h in orbit]
        if gcd(j, N) == 1:
            pairs = [tuple(sorted(pair)) for pair in pairs]
        return min(pairs)

    reps = sorted({canonical(i, j) for i, j in combinations_with_replacement(indices, 2)
                   if i < (N + 1) // 2 and j < (N + 1) // 2 and (gcd(i, N) == 1 or gcd(j, N) == 1)})
    blocks = [[(i*h % N, j*h % N) for h in orbit] for i, j in reps]

    if p != 2:
        # Simultaneous negation keeps the product unchanged. Orient
        # nonunit second indices consistently before summing by fibers.
        blocks = [[(N-i, N-j) if 2*j > N else (i, j) for i, j in block] for block in blocks]

    def totals(f):
        return matrix(ZZ, [[sum(col) for col in zip(*(f(i, j) for i, j in block))]
                           for block in blocks])

    def cusp(i, j):
        c = boundary[i] * boundary[j] % modulus
        # For each second index j, the weighted sum of the first
        # beta values must vanish on the annihilator of j.
        extra = [beta(i*x) if j == v else 0
                 for v in range(1, N//2) if p != 2 and gcd(v, N) == p
                 for x in range(N//p, N, N//p)]
        return (extra + [beta(k*i) * beta(k*j) for k in range(1, (N + 1) // 2)] +
                [c[k] for k in range(N // 2+1)])

    C = totals(cusp)

    def product(i, j, a=1):
        return (series[a*i % N] * series[a*j % N]).padded_list(3 * bound + 1)

    Q = totals(product)
    Y = totals(lambda i, j: product(i, j, pow(3, -1, N)))
    rows = C.augment(Q).pivot_rows()
    K = C[rows, :].left_kernel().basis_matrix()
    return [pair for k in rows for pair in blocks[k]], K, K * Q[rows, :], Y[rows, :]


def hecke(S, Y, B):
    return matrix(QQ, [[row[3*n] + (3*Y[i, n//3] if n % 3 == 0 else 0)
                        for n in range(B + 1)] for i, row in enumerate(S.rows())])


def generate(tag):
    N, mask, g = CASES[tag]
    H = [i for i in range(N) if mask >> i & 1]
    length = len(H) // 2
    orbit = [pow(g, k, N) for k in range(length)]
    if tag == "56B":
        orbit = [1, 13, 15, 27]
    assert {i*sign % N for i in orbit for sign in (-1, 1)} == set(H)
    group = GammaH(N, H)
    B = int((group.index() + 5) // 6)
    p = EXTRA.get(tag, 2)
    pairs, K, Q, D = products(N, orbit, B, p)
    J0 = Q.pivots()
    base = Q[:, J0].change_ring(QQ).inverse() * K
    S = Q.change_ring(QQ).rref()
    # Restrict to combinations whose images lie back in the current span.
    # All equations here are on truncated series. Lean still has to check them.
    while S.nrows():
        J = S.pivots()
        assert max(J) <= B
        Y = S[:, J0] * base * D
        T = hecke(S, Y, B)
        err = (Y - Y[:, J]*S).augment(T - T[:, J]*S[:, :B+1])
        if err.is_zero():
            break
        S = (err.left_kernel().basis_matrix()*S).rref()
    assert S.nrows()
    S = (S.denominator()*S).change_ring(ZZ).saturation().change_ring(QQ)
    weights = S[:, J0] * base
    c = weights.denominator()
    J = S.pivots()
    inv = S[:, J].inverse()
    Y = weights * D
    T = hecke(S, Y, B)
    diamond = Y[:, J] * inv
    t = T[:, J] * inv
    assert Y == diamond*S and T == t*S[:, :B+1]
    d = S.nrows()
    A = t.transpose()
    R = diamond.inverse().transpose()
    W = inv.denominator()*inv.transpose()
    pivot = c*inv.denominator()

    D = R
    bound = B
    assert S.denominator() == A.denominator() == D.denominator() == W.denominator() == 1
    assert W * (c*S[:, J]).transpose() == pivot * matrix.identity(ZZ, d)
    M = ModularSymbols(group, 2, sign=1).cuspidal_subspace()
    U, V = M.hecke_matrix(3), M.diamond_bracket_matrix(3)
    assert d == M.dimension() or tag == "40A"
    assert A.charpoly().divides(U.charpoly())
    assert (D*A*A).charpoly().divides((V.inverse()*U*U).charpoly())
    trace = (D*A*A).trace()
    assert trace > 16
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
    value = "fullTrace (maskSub _ valid) 3 (by decide)"
    if d == M.dimension():
        trace_name, statement = "trace_eq", f"{value} = {trace}"
        conclusion = "h.2 (by rw [Eisen.dimension, genus])"
        strict = "by rw [trace_eq]; norm_num"
    else:
        trace_name, statement = "trace_bound", f"({trace} : ℝ) ≤ {value}"
        conclusion, strict = "h.1", "lt_of_lt_of_le (by norm_num) trace_bound"
    factors = list(ZZ(N).factor())
    if N in (26, 34, 38, 44, 50):
        cm = (f"uniform_cm valid (by decide) (by decide)\n"
              f"    (Small69.cand_small (fs := {factors}) (Fac69.facB_sound (by decide +kernel))\n"
              "      (by decide) (by decide +kernel)) (by decide +kernel)")
    else:
        t = {32: 1, 64: 3}.get(N, 0)
        cm = (f"individual_cm valid (by decide) (by decide) {factors} {t} {len(H)}\n"
              "    (by decide +kernel) (by decide +kernel)")
    if p == 2:
        level = "Level"
        second = "fiberCoeff 2"
        rows = ""
        grouped = ""
        cusp = (f"exact Eisen.Paired.quad_cusp (partner := id) Eisen.Paired.three{N}\n"
                "    ⟨rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,\n"
                "      atInfinity i, atZero i⟩")
    else:
        level = "Multi"
        second = "fiber"
        rows = f" ∨ (e t).2.val.gcd {N} = {p}"
        group_file = "Sparse.lean.in" if N in (44, 56, 100) else "Grouped.lean.in"
        grouped = Template((HERE / group_file).read_text()).substitute(
            d=d, N=N, p=p, blocks=(N+4)//5)
        cusp = (f"exact Eisen.fiber_cusp Eisen.fiberLevel{N} rows (grouped i)\n"
                "    (atInfinity i) (atZero i)")
    fields = dict(importFiber="\nimport SectionEightThreeFiber" if p != 2 else "",
                  p=p, level=level, second=second, rows=rows, grouped=grouped, cusp=cusp, cm=cm, genus=M.dimension(), traceName=trace_name, statement=statement,
                  conclusion=conclusion, strict=strict, tag=tag, bound=bound,
                  N=N, mask=hex(mask), d=d, g=g, r=length, s=len(pairs),
                  back=length-1, tr=trace, inv=pow(3, -1, N), pivot=pivot,
                  limit=bound+1, count=3*bound+1, top=3*bound,
                  blocks=(N+4)//5, eb=(3*bound)//4+1, hb=bound//10+1,
                  db=bound//6+1, tables="\n".join(tables)+"\n")
    print(f"{tag}  {hex(mask)}  dim {d}  pairs {len(pairs)}  bound {bound}  pivot {pivot}  trace {trace}")
    if p != 2 and tag != "56B":
        level_file = Template((HERE / "MultipleLevel.lean.in").read_text())
        yield DEST / f"SectionEightThreeMulti{N}.lean", level_file.substitute(fields)
    for source, suffix in [("Data", ""), ("Expansion", "Expansion"), ("Result", "Result")]:
        if source == "Expansion" and (p != 2 or N in (32, 40, 50, 64)):
            source = "PackedExpansion"
            short = bound // 3 + 1
            fields.update(short=short, aux=qrows(c*Y[:, :short]))
        text = (HERE / f"{source}.lean.in").read_text()
        if source == "Data" and N in (44, 56, 64, 100):
            if N == 64:
                text = "import SectionEightThreeCircular\n" + text
            else:
                fields["importFiber"] = "\nimport SectionEightThreeCircular"
            proof = "CircularTwo.lean.in" if N == 64 else "Circular.lean.in"
            if N == 100:
                proof = "CircularBlock.lean.in"
                fields["parts"] = (d + 2) // 3
            text = (text[:text.index("private theorem convolution")] +
                    (HERE / proof).read_text() + "\n" +
                    text[text.index("#print axioms pivots"):])
        if tag == "56B" and source == "Data":
            text = (text[:text.index("theorem generates")] +
                    (HERE / "Klein.lean.in").read_text() + "\n" +
                    text[text.index("theorem rows"):])
        if tag == "56B" and source == "Result":
            text = ("import SectionEightThreePerm\n" +
                    text[:text.index("  Eisen.invariant_cycle")] +
                    "  Eisen.invariant_perms valid e (w i) perm rotates (weights i)\n\n" +
                    text[text.index("theorem cuspidal"):])
        if tag == "100" and source == "Data":
            text = text.replace("theorem weights : ∀ i t,", "theorem weights (i : Fin $d) : ∀ t,")
            text = text.replace("= w i t := by decide +kernel", "= w i t := by\n  fin_cases i <;> decide +kernel")

            text = (text[:text.index("theorem atInfinity")] +
                    (HERE / "Infinity.lean.in").read_text() + "\n" +
                    text[text.index("private theorem polyBound"):])
        template = Template(text)
        yield DEST / f"SectionEightThree{tag}{suffix}.lean", template.substitute(fields)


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
