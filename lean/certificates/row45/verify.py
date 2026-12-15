"""Exact discovery checks for Paper 60, Table 1 row 20. Run python3 verify.py.
Requires SymPy. This script checks finite data, not modularity or a Sturm theorem.
"""
from itertools import combinations_with_replacement
from math import gcd
import sympy as s

N = 45
D = (1, 3, 5, 9, 15, 45)
P = 120
exps = [(1, 1, 1, 0, 1, 0), (0, 1, 0, 1, 1, 1),
        (0, 3, 0, 0, 1, 0), (0, 1, 0, 0, 3, 0)]


def orders(r):
    return tuple(sum(s.Rational(N * e * gcd(c, d)**2, 24 * c * d * gcd(c, N // c))
                     for d, e in zip(D, r)) for c in D)


def eta(r):
    lead = sum(d * e for d, e in zip(D, r))
    assert lead % 24 == sum((N // d) * e for d, e in zip(D, r)) % 24 == 0
    f = [0] * (P + 1)
    f[lead // 24] = 1
    for d, e in zip(D, r):
        for i in range(d, P + 1, d):
            for _ in range(e):
                for k in range(P, i - 1, -1):
                    f[k] -= f[k - i]
    return s.Matrix(f)


def mul(f, g):
    return s.Matrix([sum(f[i] * g[n - i] for i in range(n + 1)) for n in range(P + 1)])


assert list(map(orders, exps)) == [(3, 1, 3, 1, 1, 1), (1, 1, 1, 3, 1, 3),
                                   (2, 2, 1, 2, 1, 1), (1, 1, 2, 1, 2, 2)]
f, z, u, v = map(eta, exps)
x, y = [s.Matrix([a if i % 3 == k else 0 for i, a in enumerate(f)]) for k in (1, 2)]
cols = [x, y, z, u, v]
A = s.Matrix.hstack(*cols)
pairs = list(combinations_with_replacement(range(5), 2))
B = s.Matrix.hstack(*(mul(cols[i], cols[j]) for i, j in pairs))
for relation in [mul(x, x) + 4*mul(y, z) - mul(u, u),
                 mul(x, y) + 2*mul(z, z) + mul(u, v),
                 mul(y, y) + 4*mul(x, z) - 5*mul(v, v)]:
    assert relation == s.zeros(P + 1, 1)
print("All three q-series identities agree through q^%d inclusive." % P)
for M, rows in [(A, [1, 2, 3, 4, 8]), (B, list(range(2, 13)) + [16])]:
    det = M.extract(rows, range(len(rows))).det()
    assert det != 0
    print("Minor, coefficient rows", rows, "first", len(rows), "columns, determinant", det)
print("Product columns", pairs[:12])

a, b, c, w = s.symbols('a b c w')
Q = 4*(a**2 + b**2 + c**2) - 7*(a*b + b*c + c*a)
H = s.hessian(Q, (a, b, c))
assert H.det() == -1350
binary = s.Matrix([[-(a + w**2*b + w*c), a + b + c],
                   [a + b + c, -5*(a + w*b + w**2*c)]])
assert s.rem(s.expand(binary.det() - Q), w**2 + w + 1, w) == 0
for M in [s.Matrix([[r, r**2, 2] for r in (1, w, w**2)]),
          s.Matrix([[-r**2, 1, -5*r] for r in (1, w, w**2)])]:
    assert s.gcd(M.det(), w**2 + w + 1, w) == 1
print("Fourier and binary changes invertible. Net determinant is abc Q. Hessian determinant is", H.det())

# Optional Lean output. As in Row40, use scaled inverses for small kernel checks.
def vec(xs):
    return "![" + ", ".join(map(str, xs)) + "]"


def inverse_data(name, M, samples, term):
    n = len(samples)
    mat = M.extract(samples, range(n)).T
    inv = mat.inv()
    scale = s.ilcm(*[v.q for v in inv])
    data = vec(vec(row) for row in (scale * inv).tolist())
    return f"""
def {name}Sample : Fin {n} → Fin 49 := {vec(samples)}
def {name}Inv : Fin {n} → Fin {n} → ℤ :=
  {data}

theorem {name}Check : ∀ i j, ∑ k, {term} ({name}Sample k) * {name}Inv k j =
    if i = j then {scale} else 0 := by
  decide +kernel
"""


def lean_certificate():
    src = """import Paper60.NearHurwitzWork.Level45

/-! Generated with verify.py --lean. The five lists still have to be
identified with the Fourier coefficients of actual cusp forms. -/

namespace Paper60.Row45
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def jet : Fin 5 → Fin 49 → ℤ :=
  """ + vec(vec(col[:49]) for col in cols) + """

def pairs : Fin 12 → Fin 5 × Fin 5 :=
  """ + vec(pairs[:12]) + """

def prodJet (i j : Fin 5) (n : Fin 49) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    jet i (Fin.ofNat 49 p.1) * jet j (Fin.ofNat 49 p.2)

def rel {M : Type*} [AddCommGroup M] (p : Fin 5 → Fin 5 → M) : Fin 3 → M :=
  ![p 0 0 + 4 • p 1 2 - p 3 3, p 0 1 + 2 • p 2 2 + p 3 4,
    p 1 1 + 4 • p 0 2 - 5 • p 4 4]
"""
    for i in range(3):
        src += f"""
private theorem rel{i} : ∀ n : Fin 49, rel (fun i j => prodJet i j n) {i} = 0 := by
  decide +kernel
"""
    src += """
theorem rel_jet : ∀ q (n : Fin 49), rel (fun i j => prodJet i j n) q = 0 := by
  intro q
  fin_cases q
  · exact rel0
  · exact rel1
  · exact rel2
"""
    src += inverse_data("sec", A, [1, 2, 3, 4, 8], "jet i")
    src += inverse_data("prod", B, list(range(2, 13)) + [16], "prodJet (pairs i).1 (pairs i).2")
    return src + """
end Paper60.Row45

#print axioms Paper60.Row45.rel_jet
#print axioms Paper60.Row45.secCheck
#print axioms Paper60.Row45.prodCheck
"""


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", type=Path, help="write the finite certificate to this file")
    args = parser.parse_args()
    if args.lean:
        args.lean.write_text(lean_certificate(), encoding="utf-8")
