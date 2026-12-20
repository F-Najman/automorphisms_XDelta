"""Build the numerical certificates for the even levels at 3, 5, 7 and 23.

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


FIVE = {
    "42": (42, 0x20020002002, 13),
    "36": (36, 0x800000002, 1),
    "48A": (48, 0x800080020002, 17),
    "48B": (48, 0x820000000082, 7),
    "72A": (72, 0x820082820082820082, 7),
    "72B": (72, 0x8000A00028000A0002, 17),
    "84A": (84, 0x8000208a08020a2080002, 19),
    "84B": (84, 0x802802800802002802802, 11),
    "84C": (84, 0x8800808008a2002020022, 5),
    "96A": (96, 0x802802802802802802802802, 11),
    "96B": (96, 0x820082820082820082820082, 7),
    "108A": (108, 0x8000a00028000a00028000a0002, 17),
    "108B": (108, 0x802802802802802802802802802, 11),
    "72C": (72, 0x880022880022880022, 5),
}
FIVE_EXTRA = {"36": (4,), "42": (3, 7), "48A": (3,), "48B": (3,),
              "72A": (3, 9), "72B": (3, 9)}

INERT = {
    "36I": (36, 0x802802802, 13),
    "72I": (72, 0x800002800002800002, 25),
}

SEVEN = {
    "60A": (60, 0x802802000802802, 13),
    "60B": (60, 0x8020200A0080802, 11),
}

# Use small Hecke- and diamond-stable subspaces. A lower bound above 36
# suffices at 84, 96 and 108. For 72C a strict lift to 144 improves 36.
# Each entry gives extra gcds for the search and orbit columns set to zero.
SMALL = {
    "84A": ((3, 4), ()),
    "84B": ((3, 4, 7), (36,)),
    "84C": ((3, 4), (6, 19)),
    "96A": ((3,), (22, 9, 35)),
    "96B": ((3,), (19, 34)),
    "108A": ((4,), (30, 26)),
    "108B": ((3,), (14,)),
    "72C": ((3, 9), ()),
}

# Representatives modulo sign, ordered so that multiplication acts by XOR.
KLEIN = {"56B": [1, 13, 15, 27], "60B": [1, 11, 19, 29], "72B": [1, 17, 19, 35]}


def products(N, orbit, bound, extra_gcds, prime):
    # For even N we allow second indices of gcd 2. At a cusp
    # of gcd 2 the first beta sum vanishes by oddness.

    def beta(k):
        return N - 2 * (k % N) if k % N else 0

    indices = [i for i in range(1, N) if gcd(i, N) in (1, 2, *extra_gcds)]
    power = PowerSeriesRing(ZZ, "q")
    poly = PolynomialRing(ZZ, "t")
    modulus = poly.gen()**N - 1
    series, boundary = {}, {}
    for i in indices:
        coeff = [beta(i)]
        for n in range(1, prime * bound + 1):
            coeff.append(2 * N * sum(int(d % N == i) - int(-d % N == i) for d in divisors(n)))
        series[i] = power(coeff)
        # Push the beta coefficients forward under multiplication by i.
        # This also makes sense for the extra gcd classes.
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

    if extra_gcds:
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
                 for v in range(1, N//2) if gcd(v, N) in extra_gcds
                 for x in range(N//gcd(v, N), N, N//gcd(v, N))]
        return (extra + [beta(k*i) * beta(k*j) for k in range(1, (N + 1) // 2)] +
                [c[k] for k in range(N // 2+1)])

    C = totals(cusp)

    def product(i, j, a=1):
        return (series[a*i % N] * series[a*j % N]).padded_list(prime * bound + 1)

    Q = totals(product)
    Y = totals(lambda i, j: product(i, j, pow(prime, -1, N)))
    rows = C.augment(Q).pivot_rows()
    K = C[rows, :].left_kernel().basis_matrix()
    return [pair for k in rows for pair in blocks[k]], K, K * Q[rows, :], Y[rows, :]


def hecke(S, Y, B, prime):
    return matrix(QQ, [[row[prime*n] + (prime*Y[i, n//prime] if n % prime == 0 else 0)
                        for n in range(B + 1)] for i, row in enumerate(S.rows())])


def small_span(tag, S, weights, a, t):
    # S is row-reduced. The rows of a and t give the images of its basis
    # vectors under diamond and Hecke. Remove the zero eigenspace first.
    norm = a.inverse() * t * t
    X = norm.row_space().basis_matrix()
    if tag == "84A":
        X = (norm**2 - 14*norm + 32).left_kernel().basis_matrix()
    if tag == "84B":
        X = (norm * (norm - 4)).row_space().basis_matrix()
    for col in SMALL[tag][1]:
        C = weights[:, [col]]
        while True:
            V = (X*C).left_kernel().basis_matrix()
            if V.nrows() == X.nrows():
                break
            X = V * X
            C = X.right_kernel().basis_matrix().transpose()
            C = (t*C).augment(a*C)
    return X * S


def generate(tag, prime=3):
    family = {3: "Three", 5: "Five", 7: "Seven", 23: "Inert"}[prime]
    N, mask, g = {3: CASES, 5: FIVE, 7: SEVEN, 23: INERT}[prime][tag]
    H = [i for i in range(N) if mask >> i & 1]
    length = len(H) // 2
    orbit = [pow(g, k, N) for k in range(length)]
    if tag == "96B":
        orbit = [pow(7, k, N)*pow(17, h, N) % N for h in range(2) for k in range(4)]
    if tag in KLEIN:
        orbit = KLEIN[tag]
        assert all(min(a*b % N, -a*b % N) == orbit[i ^ j]
                   for i, a in enumerate(orbit) for j, b in enumerate(orbit))
    assert {i*sign % N for i in orbit for sign in (-1, 1)} == set(H)
    group = GammaH(N, H)
    B = int((group.index() + 5) // 6)
    if tag in SMALL:
        extra_gcds = {84: (3, 4, 7), 108: (3, 4)}.get(N, SMALL[tag][0])
    elif prime == 23:
        extra_gcds = (4,) if N == 36 else (3, 9)
    elif prime == 7:
        extra_gcds = (3, 4, 5)
    elif prime == 5:
        extra_gcds = FIVE_EXTRA[tag]
    else:
        extra_gcds = (EXTRA[tag],) if tag in EXTRA else ()
    classes = " ∨ ".join(f"j.val.gcd {N} = {x}" for x in extra_gcds)
    pairs, K, Q, D = products(N, orbit, B, SMALL[tag][0] if tag in SMALL else extra_gcds, prime)
    J0 = Q.pivots()
    base = Q[:, J0].change_ring(QQ).inverse() * K
    S = Q.change_ring(QQ).rref()
    # Restrict to combinations whose images lie back in the current span.
    # All equations here are on truncated series. Lean still has to check them.
    while S.nrows():
        J = S.pivots()
        assert max(J) <= B
        Y = S[:, J0] * base * D
        T = hecke(S, Y, B, prime)
        err = (Y - Y[:, J]*S).augment(T - T[:, J]*S[:, :B+1])
        if err.is_zero():
            break
        S = (err.left_kernel().basis_matrix()*S).rref()
    assert S.nrows()
    if tag == "72I":
        # The nonzero eigenspaces of norm 64 and 24 together give 288.
        # A further T_23 eigenvector of eigenvalue 4 makes this strict.
        op = T[:, J]
        X = ((op**2-16)*op).row_space().basis_matrix()
        X = X.stack((op-4).left_kernel().basis_matrix()[:1, :])
        S = (X*S).rref()
    if tag in SMALL:
        S = small_span(tag, S, S[:, J0] * base, Y[:, J], T[:, J])
    S = (S.denominator()*S).change_ring(ZZ).saturation().change_ring(QQ)
    weights = S[:, J0] * base
    c = weights.denominator()
    J = S.pivots()
    inv = S[:, J].inverse()
    Y = weights * D
    T = hecke(S, Y, B, prime)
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
    U, V = M.hecke_matrix(prime), M.diamond_bracket_matrix(prime)
    assert d == M.dimension() or tag in ("40A", "72I") or tag in SMALL
    assert A.charpoly().divides(U.charpoly())
    assert (D*A*A).charpoly().divides((V.inverse()*U*U).charpoly())
    trace = (D*A*A).trace()
    if tag == "72C":
        assert trace == 36
    elif tag in INERT:
        assert trace == (304 if N == 72 else 0)
    else:
        assert trace > (prime + 1)**2
    if tag in SMALL:
        used = [i for i in range(weights.ncols()) if not weights.column(i).is_zero()]
        weights = weights[:, used]
        pairs = [pairs[i*length+j] for i in used for j in range(length)]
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
    value = f"fullTrace (maskSub _ valid) {prime} (by decide)"
    if d == M.dimension():
        trace_name, statement = "trace_eq", f"{value} = {trace}"
        conclusion = "h.2 (by rw [Eisen.dimension, genus])"
        strict = "by rw [trace_eq]; norm_num"
    else:
        trace_name, statement = "trace_bound", f"({trace} : ℝ) ≤ {value}"
        conclusion, strict = "h.1", "lt_of_lt_of_le (by norm_num) trace_bound"
    factors = list(ZZ(N).factor())
    if tag == "96A":
        cm = "cm96A valid"
    elif N in (26, 34, 38, 44, 50):
        cm = (f"uniform_cm valid (by decide) (by decide)\n"
              f"    (Small69.cand_small (fs := {factors}) (Fac69.facB_sound (by decide +kernel))\n"
              "      (by decide) (by decide +kernel)) (by decide +kernel)")
    else:
        t = {32: 1, 36: 1, 64: 3, 72: 2, 96: 2, 108: 6}.get(N, 0)
        cm = (f"individual_cm valid (by decide) (by decide) {factors} {t} {len(H)}\n"
              "    (by decide +kernel) (by decide +kernel)")
    if not extra_gcds:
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
        rows = " ∨ " + classes.replace("j.val", "(e t).2.val")
        group_file = "Sparse.lean.in" if prime >= 5 or N in (44, 56, 100) else "Grouped.lean.in"
        grouped = Template((HERE / group_file).read_text()).substitute(
            d=d, N=N, classes=classes, blocks=(N+4)//5)
        cusp = (f"exact Eisen.fiber_cusp Eisen.fiberLevel{N} rows (grouped i)\n"
                "    (atInfinity i) (atZero i)")
        if len(extra_gcds) > 1:
            cusp = (f"exact Eisen.fiber_cusp_of_rows Eisen.periods{N}\n"
                    f"    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.fibers{N} _ (rows t).2.2⟩)\n"
                    "    (grouped i) (atInfinity i) (atZero i)")
    prime_fact = f"local instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩\n\n" if prime >= 5 else ""
    fields = dict(primeFact=prime_fact, prime=prime, family=family, extraOpen=" Three" if prime >= 5 else "",
                  importFiber="\nimport SectionEightThreeFiber" if extra_gcds else "",
                  p=" or ".join(map(str, extra_gcds)), classes=classes, level=level, second=second, rows=rows, grouped=grouped, cusp=cusp, cm=cm, genus=M.dimension(), traceName=trace_name, statement=statement,
                  conclusion=conclusion, strict=strict, tag=tag, bound=bound,
                  N=N, mask=hex(mask), d=d, g=g, r=length, s=len(pairs),
                  back=length-1, tr=trace, inv=pow(prime, -1, N), pivot=pivot,
                  limit=bound+1, count=prime*bound+1, top=prime*bound,
                  blocks=(N+4)//5, eb=(prime*bound)//4+1, hb=bound//10+1,
                  db=bound//6+1, tables="\n".join(tables)+"\n")
    print(f"{tag}  {hex(mask)}  dim {d}  pairs {len(pairs)}  bound {bound}  pivot {pivot}  trace {trace}")
    if extra_gcds and tag != "56B" and tag not in INERT:
        source = (HERE / "MultipleLevel.lean.in").read_text()
        if len(extra_gcds) > 1:
            source = (source[:source.index("theorem fiberLevel")] +
                      (HERE.parent / "five/SeveralLevel.lean.in").read_text())
        level_file = Template(source)
        yield DEST / f"SectionEight{family}Multi{N}.lean", level_file.substitute(fields)
    for source, suffix in [("Data", ""), ("Expansion", "Expansion"), ("Result", "Result")]:
        if source == "Expansion" and (extra_gcds or N in (32, 40, 50, 64)):
            source = "PackedExpansion"
            short = bound // prime + 1
            fields.update(short=short, aux=qrows(c*Y[:, :short]))
            if prime in (7, 23):
                fields["extraOpen"] = " Three Five"
            fields["seriesModule"] = "FiveSeries" if prime >= 5 else "ThreePacked"
            fields["digitProof"] = "Five.digits (by decide)" if prime >= 5 else "by decide +kernel"
            for key in ("count", "short", "limit"):
                k = fields[key]
                if prime >= 5:
                    fields[key + "Series"] = f"(series radius {k-1})"
                    fields[key + "Proof"] = f"(series_eq radius {k-1})"
                else:
                    fields[key + "Series"] = f"(fun j => pack radius {k} (fourier j))"
                    fields[key + "Proof"] = "(fun _ => rfl)"
        text = (HERE / f"{source}.lean.in").read_text()
        if source == "Data" and (prime >= 5 or N in (44, 56, 64, 100)):
            if N == 64:
                text = "import SectionEightThreeCircular\n" + text
            else:
                fields["importFiber"] = "\nimport SectionEightThreeCircular"
            proof = "CircularTwo.lean.in" if N == 64 else "Circular.lean.in"
            if N == 100 or tag in SMALL:
                proof = "CircularBlock.lean.in"
                fields["parts"] = (d + 2) // 3
            text = (text[:text.index("private theorem convolution")] +
                    (HERE / proof).read_text() + "\n" +
                    text[text.index("#print axioms pivots"):])
        if tag == "96A" and source == "Result":
            text = "import SectionEightFiveCM96\n" + text
        if tag == "96B" and source == "Data":
            text = (text[:text.index("theorem generates")] +
                    (HERE.parent / "five/DoubleCycle.lean.in").read_text() + "\n" +
                    text[text.index("theorem rows"):])
        if tag == "96B" and source == "Result":
            text = ("import SectionEightFiveDouble\n" +
                    text[:text.index("  Eisen.invariant_cycle")] +
                    "  Eisen.invariant_double valid e (w i) generates cycle flip rotates flips (weights i)\n\n" +
                    text[text.index("theorem cuspidal"):])
        if tag in KLEIN and source == "Data":
            fields.update(a1=orbit[1], a2=orbit[2], a3=orbit[3])
            text = (text[:text.index("theorem generates")] +
                    (HERE / "Klein.lean.in").read_text() + "\n" +
                    text[text.index("theorem rows"):])
        if tag in KLEIN and source == "Result":
            text = ("import SectionEightThreePerm\n" +
                    text[:text.index("  Eisen.invariant_cycle")] +
                    "  Eisen.invariant_perms valid e (w i) perm rotates (weights i)\n\n" +
                    text[text.index("theorem cuspidal"):])
        if (N in (60, 72, 100) or tag in SMALL) and source == "Data":
            text = text.replace("theorem weights : ∀ i t,", "theorem weights (i : Fin $d) : ∀ t,")
            text = text.replace("= w i t := by decide +kernel", "= w i t := by\n  fin_cases i <;> decide +kernel")

            text = (text[:text.index("theorem atInfinity")] +
                    (HERE / "Infinity.lean.in").read_text() + "\n" +
                    text[text.index("private theorem polyBound"):])
        if (prime == 23 or tag == "72C") and source == "Result":
            text = text.replace("Hecke trace and modularity", "Hecke trace")
            text = (text[:text.index("theorem small_cm")] +
                    text[text.index("#print axioms valid"):]).replace(
                        "SectionEight${family}${level}", "SectionEightFive${level}")
            text = text.replace("#print axioms small_cm\n#print axioms modular\n", "")
        if prime == 23 and source == "Data":
            text = text.replace("maxRecDepth 10000", "maxRecDepth 50000")
            # Use two short lookups in place of a linear scan through a long series.
            chunks = [[list(row[i:i+48]) for i in range(0, len(row), 48)] for row in c*S]
            chunk_defs = "".join(f"private def row{i} : List (List ℤ) := {v}\n"
                                 for i, v in enumerate(chunks))
            chunk_rows = vec(f"row{i}" for i in range(d))
            code = fields["tables"]
            fields["tables"] = (code[:code.index("def qTable")] + chunk_defs +
                f"def qTable : Fin {d} → List (List ℤ) :=\n  {chunk_rows}\n"
                f"def q (i : Fin {d}) (n : ℕ) : ℤ := ((qTable i).getD (n / 48) []).getD (n % 48) 0\n" +
                code[code.index("def degrees"):])
        if prime == 23 and source == "PackedExpansion":
            fields["seriesModule"] = "InertSeries"
            fields["digitProof"] = "Five.digits_le (D := 524288) (by decide)"
            for key in ("count", "short", "limit"):
                k = fields[key]
                fields[key + "Series"] = f"(fast radius {k-1})"
                fields[key + "Proof"] = f"(fast_eq radius {k-1} (by decide))"
            text = text.replace("65536", "524288").replace("2^80", "2^96")
            text = text.replace("maxRecDepth 20000", "maxRecDepth 65000")
        if tag in SMALL and source == "PackedExpansion":
            if N >= 108:
                fields["digitProof"] = "Five.digits_le (D := 262144) (by decide)"
                text = text.replace("65536", "262144").replace("2^80", "2^96")
        template = Template(text)
        yield DEST / f"SectionEight{family}{tag}{suffix}.lean", template.substitute(fields)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("tag", nargs="?", choices=[*CASES, *FIVE, *SEVEN, *INERT])
    args = parser.parse_args()
    for tag in [args.tag] if args.tag else [*CASES, *FIVE, *SEVEN, *INERT]:
        for path, text in generate(tag, 23 if tag in INERT else 7 if tag in SEVEN else 5 if tag in FIVE else 3):
            if args.check:
                if path.read_text() != text:
                    raise ValueError(f"{path.name} differs from regenerated file")
            else:
                if not path.exists() or path.read_text() != text:
                    path.write_text(text)
