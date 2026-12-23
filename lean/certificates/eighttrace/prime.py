"""Reproduce the prime and prime-power weight-one product certificates with SageMath.

Run prime.py --check with Sage's Python to compare the sixteen generated
modules byte for byte. Lean checks the witnesses independently. In particular
the generator need not span the entire space of cusp forms.
"""
import argparse
import csv
from math import gcd
from itertools import combinations_with_replacement
from pathlib import Path

from sage.all import PolynomialRing, PowerSeriesRing, QQ, ZZ, divisors, matrix, euler_phi, is_prime, prime_divisors

HERE = Path(__file__).resolve().parent
DEST = HERE.parents[1] / "companions/gonality"
SATURATED = {"37H4", "43H6", "61H12", "61H20"}


def cases():
    with (HERE / "trace-jobs.csv").open() as f:
        for row in csv.DictReader(f):
            if row["status"] in {"proved by products and theta", "proved by Eisenstein products"}:
                assert row["proof_prime"] == "2"
                yield int(row["N"]), int(row["mask_hex"], 16)


def vec(v):
    return "![" + ", ".join(map(str, v)) + "]"


def mat(m):
    return "![" + ",\n  ".join(map(vec, m)) + "]"


def qrows(m):
    return "![" + ",\n  ".join(vec(v)[1:] for v in m) + "]"


def product_matrices(N, mask):
    H = [k for k in range(N) if mask >> k & 1]
    r = (N - 1) // 2
    # Products are unchanged by simultaneous negation.
    m = len(H) // 2
    g = next(g for g in H if {s * pow(g, j, N) % N
                              for s in (1, -1) for j in range(m)} == set(H))
    orb = [pow(g, j, N) for j in range(m)]
    psi = N
    for p in prime_divisors(N):
        psi = psi // p * (p + 1)
    B = int(-(-(psi * euler_phi(N)) // (6 * len(H))))
    b = 2 * B

    def beta(i):
        return 0 if i % N == 0 else N - 2 * (i % N)

    def e(i, n):
        if not n:
            return beta(i)
        return 2 * N * sum(int(d % N == i) - int(-d % N == i) for d in divisors(n))

    R = PowerSeriesRing(ZZ, "q")
    E = [R([e(i, n) for n in range(b + 1)]) for i in range(N)]
    P = PolynomialRing(ZZ, "t")
    L = P.gen()**N - 1
    V = {i: P([beta(k * pow(i, -1, N)) for k in range(N)]) for i in range(1, N) if gcd(i, N) == 1}

    def product(i, j, a=1):
        return (E[i*a % N] * E[j*a % N]).padded_list(b + 1)

    def cusp(i, j):
        # Both signs in the cotangent formula cancel. The cyclic convolution
        # and the products at infinity are even, so use half the rows here.
        c = V[i] * V[j] % L
        return ([beta(a*i) * beta(a*j) for a in range(1, r + 1)] +
                [c[k] for k in range(r + 1)])

    def canonical(i, j):
        return min(tuple(sorted(min(t*a % N, -t*a % N) for a in (i, j))) for t in orb)

    def orbit(pair):
        return [(pair[0]*h % N, pair[1]*h % N) for h in orb]

    def totals(f):
        return matrix(ZZ, [[sum(col) for col in zip(*(f(*p) for p in orbit(pair)))]
                           for pair in reps])

    units = [k for k in range(1, r + 1) if gcd(k, N) == 1]
    reps = sorted({canonical(*p) for p in combinations_with_replacement(units, 2)})
    A = totals(product)
    C = totals(cusp)
    D = totals(lambda i, j: product(i, j, pow(2, -1, N)))
    # Discard redundant rows before computing combinations vanishing at all cusps.
    I = C.augment(A).pivot_rows()
    K = C[I, :].left_kernel().basis_matrix()
    pairs = [p for k in I for p in orbit(reps[k])]
    return g, orb, B, pairs, K, K * A[I, :], D[I, :]


def generate(N, mask):
    g, orb, B, pairs, K, Q, D = product_matrices(N, mask)
    b = 2 * B
    composite = not is_prime(N)
    size = bin(mask).count("1")
    tag = str(N) if size == 2 else f"{N}H{size}"
    saturated = tag in SATURATED
    S = Q.saturation().change_ring(QQ) if saturated else Q.change_ring(QQ).rref()
    J = S.pivots()
    d = len(J)
    sj = S[:, J].inverse()
    weights = S[:, J] * Q[:, J].change_ring(QQ).inverse() * K
    c = weights.denominator()
    rows = [[c * w for w in row for _ in orb] for row in weights]

    # Operators act on rows here. Lean uses columns, and needs the inverse
    # diamond for the adjoint, whereas the Hecke formula uses the direct one.
    Y = weights * D
    T = matrix(QQ, [[row[2*n] + (2 * Y[i, n//2] if n % 2 == 0 else 0)
                     for n in range(B + 1)] for i, row in enumerate(S.rows())])
    t = T[:, J] * sj
    diamond = Y[:, J] * sj
    inv = diamond.inverse()
    assert Y == diamond * S and T == t * S[:, :B+1]
    assert (c*S).denominator() == t.denominator() == inv.denominator() == 1
    trace = (inv * t * t).trace()

    expand = f": ∀ i (n : Fin {b+1})"
    check = f": ∀ (i : Fin {d}) (n : Fin {B+1})"
    tactic = "by decide +kernel"
    blocks = ""
    expanded = tactic
    if saturated or len(pairs) > 160:
        # Split by degree so the kernel can share the expensive convolution
        # computations between forms.
        expanded = "by\n  intro i n"
        for a in range(0, b+1, 16):
            size = min(16, b+1-a)
            blocks += f"""private theorem at{a} : ∀ i (n : Fin {size}),
    jet e (w i) ({a} + n.val) = q i ({a} + n.val) := by decide +kernel

"""
            if a + size <= b:
                expanded += f"\n  by_cases hn{a} : n.val < {a+size}"
            else:
                expanded += "\n  case neg =>"
            bullet = "· " if a + size <= b else "  "
            expanded += f"""
  {bullet}have h := at{a} i ⟨n.val - {a}, by omega⟩
    change jet e (w i) ({a} + (n.val - {a})) = q i ({a} + (n.val - {a})) at h
    rwa [show {a} + (n.val - {a}) = n.val by omega] at h"""
    if saturated:
        minor = f"""def W : Matrix (Fin {d}) (Fin {d}) ℤ :=
  {mat(sj.denominator()*sj.transpose())}

theorem pivots : ∀ i j, ∑ k, W i k * q j (degrees k) =
    if i = j then {c*sj.denominator()} else 0 := by decide +kernel"""
    else:
        minor = f"theorem pivots : ∀ i j, q j (degrees i) = if i = j then {c} else 0 := by decide +kernel"

    prefix = "UnitRow." if composite else ""
    first = "units" if composite else "nonzero"
    scale = "dilate" if composite else "scale"
    instance = "" if composite else f"private instance : Fact (Nat.Prime {N}) := ⟨by decide⟩\n"
    orbit = f"""{instance}def e : Fin {len(pairs)} → Pair {N} :=
  {vec(pairs)}
def w : Fin {d} → Fin {len(pairs)} → ℤ :=
  {mat(rows)}

"""
    tables = f"""def qTable : Fin {d} → List ℤ :=
  {qrows(c*S)}

def q (i : Fin {d}) (n : ℕ) : ℤ := (qTable i).getD n 0

def A : Matrix (Fin {d}) (Fin {d}) ℤ :=
  {mat(t.transpose())}

def D : Matrix (Fin {d}) (Fin {d}) ℤ :=
  {mat(inv.transpose())}

def degrees : Fin {d} → ℕ := {vec(J)}

"""
    if N == 81:
        # Keep the checked signed orbit and split the longer kernel checks
        # across modules. The existing coefficients must agree exactly.
        source = (DEST / "SectionEightEisen81Orbit.lean").read_text()
        if orbit not in source:
            raise SystemExit("Level 81 orbit differs from the computed basis")
        return tag, f"""import SectionEightEisen81Orbit

/-! Generated by certificates/eighttrace/prime.py. The operator checks use these tables. -/

namespace Paper60.OggPort.Scan.Eisen.Level{tag}
set_option maxHeartbeats 0
set_option maxRecDepth 10000

{tables}{minor}

theorem traceChecked : (D * A * A).trace = {trace} := by decide +kernel

#print axioms pivots
#print axioms traceChecked
end Paper60.OggPort.Scan.Eisen.Level{tag}
"""

    return tag, f"""import SectionEightEisenForms

/-! Generated by certificates/eighttrace/prime.py. Every boundary value and jet is checked in Lean. -/

namespace Paper60.OggPort.Scan.Eisen.Level{tag}
open Paper60.IndependentWork.GenusEnumeration
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false
{orbit}theorem boundary (i : Fin {d}) : {prefix}Boundary e (w i) where
  {first} := by decide +kernel
  atInfinity := (show ∀ j : Fin {d}, ∀ a : ZMod {N},
    ∑ t, w j t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0 by decide +kernel) i
  atZero := (show ∀ j : Fin {d}, ∀ k : ZMod {N},
    ∑ t, w j t * {prefix}conv ({prefix}poly (e t).1) ({prefix}poly (e t).2) k = 0 by decide +kernel) i


{tables}{blocks}theorem expanded {expand}, jet e (w i) n = q i n := {expanded}

theorem heckeChecked {check},
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet ({scale} e {pow(2, -1, N)}) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n := {tactic}

theorem diamondChecked {check},
    jet ({scale} e 2) (w i) n = ∑ j, D j i * q j n := {tactic}

{minor}

theorem traceChecked : (D * A * A).trace = {trace} := by decide +kernel

#print axioms boundary
#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked
#print axioms traceChecked

end Paper60.OggPort.Scan.Eisen.Level{tag}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    jobs = list(cases())
    assert len(jobs) == 16
    for level, subgroup in jobs:
        tag, body = generate(level, subgroup)
        path = DEST / f"SectionEightEisen{tag}.lean"
        if args.check:
            if path.read_text() != body:
                raise SystemExit(f"Certificate mismatch in {path.name}")
        else:
            path.write_text(body)
        print(path.name)
