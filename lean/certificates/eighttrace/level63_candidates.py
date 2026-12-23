"""Numerical input for the Section 8 worker at 63. No Lean proof is claimed.

Use Sage's Python. Run without arguments for a summary, or pass one mask
to print candidate Lean definitions. No files are modified by this script.
"""
import argparse
from sage.all import QQ, ZZ, matrix
from prime import product_matrices, vec, mat, qrows

MASKS = (0x4490014002800922, 0x6880800180010116, 0x40840a0420502102, 0x40a05020040a0502)


def hecke(S, Y, B):
    return matrix(QQ, [[row[2*n] + (2*Y[i, n//2] if n % 2 == 0 else 0)
                        for n in range(B + 1)] for i, row in enumerate(S.rows())])


def candidate(mask, emit=False):
    g, orb, B, pairs, K, Q, D = product_matrices(63, mask)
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
    if not S.nrows():
        if emit:
            raise SystemExit("No nonzero stable subspace with these unit rows")
        print(hex(mask), "no nonzero candidate in this span")
        return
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
    assert S.denominator() == A.denominator() == R.denominator() == W.denominator() == 1
    assert W*(c*S[:, J]).transpose() == pivot*matrix.identity(ZZ, d)
    trace = (R*A*A).trace()
    print(f"-- {hex(mask)}  generator {g}  dimension {d}  bound {B}  pivot {pivot}  candidate trace {trace}")
    if emit:
        rows = [[c*w for w in row for _ in orb] for row in weights]
        print(f"def e : Fin {len(pairs)} → Pair 63 :=\n  {vec(pairs)}")
        print(f"def w : Fin {d} → Fin {len(pairs)} → ℤ :=\n  {mat(rows)}")
        print(f"def qTable : Fin {d} → List ℤ :=\n  {qrows(c*S)}")
        print(f"def q (i : Fin {d}) (n : ℕ) : ℤ := (qTable i).getD n 0")
        print(f"def degrees : Fin {d} → ℕ := {vec(J)}")
        for name, M in [("A", A), ("D", R), ("W", W)]:
            print(f"def {name} : Matrix (Fin {d}) (Fin {d}) ℤ :=\n  {mat(M)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mask", nargs="?", type=lambda s: int(s, 0), choices=MASKS)
    args = parser.parse_args()
    if args.mask is None:
        for mask in MASKS:
            candidate(mask)
    else:
        candidate(args.mask, True)
