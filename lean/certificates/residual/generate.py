"""Generate the Lean certificates for finite invariant cusp-form families.

Run from the lean directory with Python 3 and SymPy. Lean separately checks
the modularity of each eta quotient, its Euler coefficients, the Hecke
matrix up to the Sturm bound, and a left inverse for the coefficient matrix
of the raised forms.
"""

from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path

from sympy import Matrix, divisors, factorint


OUTPUT = Path(__file__).resolve().parents[2] / "Paper60" / "SectionSeven"

# Each source specifies its divisors, eta exponents, and rows of the family in
# that eta basis. A cyclic family instead uses one eta quotient and its T_p image.
SOURCES = {
    (11, 2): ([(2, 2)], [[1]], (275,)),
    (23, 3): ([(2, 2)], None, (230, 253, 299)),
    (23, 5): ([(2, 2)], None, (276, 414)),
    (33, 7): ([(0, 2, 0, 2), (1, 1, 1, 1), (2, 0, 2, 0)],
              [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (264, 330, 396)),
    (35, 2): ([(0, 2, 2, 0), (1, 1, 1, 1), (2, 0, 0, 2)],
              [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (245,)),
    (68, 3): ([(0, 2, 0, 0, 2, 0), (-1, 2, 1, 1, 2, -1), (1, 2, -1, -1, 2, 1),
                 (-2, 5, -1, 2, -1, 1), (-1, 5, -2, 1, -1, 2),
                 (1, -1, 2, -1, 5, -2), (2, -1, 1, -2, 5, -1)],
              [[2, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1]], (272,)),
    (75, 2): ([(0, 0, 1, 1, 1, 1), (0, 1, 1, 1, 1, 0),
                 (1, 0, 1, 1, 0, 1), (1, 1, 1, 1, 0, 0)],
              [[1, 0, 0, 0], [-5, -1, -1, -1], [0, 0, 0, 1]], (225,)),
    (104, 3): ([(-1, 2, 0, 1, 1, 0, 2, -1), (1, 0, 2, -1, -1, 2, 0, 1),
                 (-1, 1, 3, -1, 1, 1, -1, 1), (-1, 3, 1, -1, 1, -1, 1, 1),
                 (1, -1, 1, 1, -1, 3, 1, -1), (1, 1, -1, 1, -1, 1, 3, -1),
                 (-1, 3, -1, 1, 1, -1, 3, -1), (1, -1, 3, -1, -1, 3, -1, 1)],
               [[2, -2, -1, -1, -1, -1, -2, -2]], (208,)),
    (110, 3): ([(0, 0, 0, 2, 0, 0, 0, 2), (0, 0, 1, 1, 1, 1, 0, 0),
                 (0, 0, 2, 0, 0, 0, 2, 0), (0, 1, 0, 1, 0, 1, 0, 1),
                 (0, 2, 0, 0, 0, 2, 0, 0), (1, 0, 1, 0, 1, 0, 1, 0),
                 (1, 1, 0, 0, 0, 0, 1, 1), (2, 0, 0, 0, 2, 0, 0, 0),
                 (-1, 2, 1, 0, -1, 2, 1, 0), (0, 1, 2, -1, 0, 1, 2, -1),
                 (1, 0, -1, 2, 1, 0, -1, 2)],
               [[0, 3, 0, 0, -2, 2, -3, -1, 4, 1, 6],
                [30, -4, 10, 28, 4, 2, 4, 1, -10, 1, -8]], (220,)),
    (78, 5): ([(0, 0, 1, 1, 1, 1, 0, 0), (0, 1, 1, 0, 1, 0, 0, 1),
                (1, 0, 0, 1, 0, 1, 1, 0), (1, 1, 0, 0, 0, 0, 1, 1),
                (-1, 1, 2, 0, 2, 0, -1, 1), (0, 1, -1, 2, 1, 0, 2, -1),
                (0, 2, 1, -1, 1, -1, 0, 2), (1, -1, 0, 2, 0, 2, 1, -1),
                (2, -1, 1, 0, -1, 2, 0, 1), (-1, 2, 2, -1, 2, -1, -1, 2)],
              [[1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 1, -1, -2, 3, -1, 2],
               [10, 8, -6, -2, 6, -6, -6, 12, -6, 4]], (234, 312)),
    (78, 7): ([(0, 0, 1, 1, 1, 1, 0, 0), (0, 1, 1, 0, 1, 0, 0, 1),
                (1, 0, 0, 1, 0, 1, 1, 0), (1, 1, 0, 0, 0, 0, 1, 1),
                (-1, 1, 2, 0, 2, 0, -1, 1), (0, 1, -1, 2, 1, 0, 2, -1),
                (0, 2, 1, -1, 1, -1, 0, 2), (1, -1, 0, 2, 0, 2, 1, -1),
                (2, -1, 1, 0, -1, 2, 0, 1)],
              [[1, 2, 1, 1, -1, -1, -1, 0, -1], [1, 0, -1, 1, -1, -1, 1, 2, -1],
               [0, 1, -1, 0, -2, -2, 1, 3, -2]], (390,)),
    (128, 3): ([(0, 0, 0, 1, 0, 1, 2, 0), (0, 2, 1, 0, 1, 0, 0, 0),
                 (0, 0, 0, 1, 1, -1, 1, 2), (0, 0, 0, 3, 0, -1, 2, 0)],
               [[2, 0, -4, -1], [2, 0, 4, 1], [0, 1, 16, 4]], (256,)),
    (266, 5): ([(0, 0, 0, 0, 1, 1, 1, 1), (1, 1, 1, 1, 0, 0, 0, 0),
                 (-1, 2, 2, -1, 1, 0, 0, 1), (-1, 3, 0, 0, 3, -1, 0, 0),
                 (0, 0, -1, 3, 0, 0, 3, -1), (0, 0, 3, -1, 0, 0, -1, 3),
                 (0, 1, 1, 0, 2, -1, -1, 2), (1, 0, 0, 1, -1, 2, 2, -1),
                 (2, -1, -1, 2, 0, 1, 1, 0), (3, -1, 0, 0, -1, 3, 0, 0)],
               [[19, -1, 3, 0, 0, 0, 3, -3, -3, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
                [0, 0, 0, 0, 1, 1, 0, 0, 0, 0]], (266,)),

    (96, 7): ([(0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0),
                (0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0),
                (0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0)],
              [[3, 1, -4]], ()),

}

# Prime-level cyclic families generated from one eta quotient.
WORDS47 = [[], [2], [3], [2, 2]]
WORDS59 = [[], [2], [3], [2, 2], [5]]
WORDS71 = [[], [2], [3], [2, 2], [5], [2, 3]]
WORD_SOURCES = {
    (47, 2): (WORDS47, (235,)),
    (47, 5): (WORDS47, (282,)),
    (59, 2): (WORDS59, (295,)),
    (59, 3): (WORDS59, (236,)),
    (59, 5): (WORDS59, (354,)),
    (71, 2): (WORDS71, (213,)),
    (71, 3): (WORDS71, (284,)),
    (71, 5): (WORDS71, (426,)),
    (83, 2): ([[], [2], [3], [2, 2], [5], [7]], (249,)),
    (107, 3): ([[], [2], [3], [2, 2], [5], [2, 3], [3, 3]], (214,)),
    (131, 3): ([[], [2], [3], [2, 2], [5], [2, 3], [7], [2, 2, 2], [3, 3], [11]], (262,)),
    (227, 2): ([[], [2], [3], [2, 2], [5], [2, 3], [7], [2, 2, 2], [3, 3], [2, 5],
                [11], [19]], (227,)),
    (239, 2): ([[], [2], [3], [2, 2], [5], [2, 3], [7], [2, 2, 2], [3, 3], [2, 5],
                [11], [2, 2, 3], [13], [2, 7], [3, 5], [2, 2, 2, 2], [2, 2, 5]], (239,)),
    (251, 2): ([[], [2], [3], [2, 2], [5], [2, 3], [7], [2, 2, 2], [3, 3], [2, 5],
                [11], [2, 2, 3], [13], [2, 7], [3, 5], [17], [3, 7]], (251,)),

}

COMPOSITE_WORD_SOURCES = {
    (212, 3): ((0, 2, 0, 0, 2, 0), [[], [3], [5], [3, 3]], (212,)),
    (116, 3): ((0, 2, 0, 0, 2, 0), [[], [3], [5]], (232,)),
    (123, 5): ((1, 1, 1, 1), [[], [2], [2, 2], [5], [7], [2, 2, 2]], (246,)),
    (62, 3): ((1, 1, 1, 1), [[], [3], [5], [7]], (248,)),
    (87, 2): ((1, 1, 1, 1), [[], [2], [2, 2], [5], [7]], (261,)),
    (158, 3): ((1, 1, 1, 1), [[], [3], [5], [7], [3, 3], [11], [3, 5]], (316,)),
    (87, 5): ((1, 1, 1, 1), [[], [2], [2, 2], [5], [7]], (348,)),
    (62, 5): ((1, 1, 1, 1), [[], [3], [5], [7]], (372,)),

}




def eta_coefficients(ds, exponents, precision):
    order, remainder = divmod(sum(d * r for d, r in zip(ds, exponents)), 24)
    assert remainder == 0 and order > 0
    q = [0] * (precision + 1)
    q[order] = 1
    for d, exponent in zip(ds, exponents):
        for step in range(d, precision - order + 1, d):
            for _ in range(abs(exponent)):
                if exponent > 0:
                    for n in range(precision, step - 1, -1):
                        q[n] -= q[n - step]
                else:
                    for n in range(step, precision + 1):
                        q[n] += q[n - step]
    return order, q


def hecke_coefficients(p, q):
    return [q[p * n] + (p * q[n // p] if n % p == 0 else 0)
            for n in range((len(q) - 1) // p + 1)]


def packed_jet(coefficients):
    width = max((abs(a).bit_length() for a in coefficients), default=0) + 1
    offset = 1 << (width - 1)
    value = sum((a + offset) << (width * j) for j, a in enumerate(coefficients))
    return f"(decode {width} {hex(value)})"


def euler_step(q, d, positive):
    """Multiply or divide by the pentagonal Euler series to the given precision."""
    terms = sorted((d * (k * (3 * k - 1) // 2), 1 - 2 * (k % 2))
                   for k in range(-35, 36) if k)
    result = list(q)
    for n in range(len(q)):
        result[n] += sum(sign * q[n - r] if positive else -sign * result[n - r]
                         for r, sign in terms if r <= n)
    return result


def long_jet_check(ds, exponents, orders, eta_jets, precision, M):
    m = len(exponents)
    source = f"private def etaQ : Fin {m} → ℕ → ℤ :=\n  "
    source += vec(packed_jet(row) for row in eta_jets) + "\n\n"
    for i, exponent in enumerate(exponents):
        row = [int(j == orders[i]) for j in range(precision + 1)]
        names = [f"(jetMonomial (orders {i}))"]
        checks = []
        steps = [(d, e > 0) for d, e in zip(ds, exponent) for _ in range(abs(e))]
        for j, (d, positive) in enumerate(steps):
            row = euler_step(row, d, positive)
            if j + 1 == len(steps):
                assert row == eta_jets[i]
                names.append(f"(etaQ {i})")
            else:
                stage = f"stage{i}_{j}"
                source += f"private def {stage} : PackedJet := {packed_jet(row)}\n"
                names.append(stage)
            a, b = names[-2:] if positive else names[-2:][::-1]
            check = f"check{i}_{j}"
            source += f"""private theorem {check} : ∀ n : Fin ({precision} + 1),
    sparseCoefficient {d} {a} n = {b} n := by decide +kernel
"""
            checks.extend(("by decide", check))
        source += f"""
private theorem checkedEta{i} (n : ℕ) (hn : n ≤ {precision}) :
    coeffLin {M} n (etaForm (etaData {i})) = (etaQ {i} n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := {precision}) (N := {M}) (by decide)
    ds (exponents {i}) (orders {i}) (by decide) (by decide)
    [{", ".join(names[1:-1])}] (etaQ {i}) ⟨{", ".join(checks)}, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

"""
    cases = "\n".join(f"  · exact checkedEta{i} n hn" for i in range(m))
    source += f"""private theorem etaCoeff (i : Fin {m}) (n : ℕ) (hn : n ≤ {precision}) :
    coeffLin {M} n (etaForm (etaData i)) = (etaQ i n : ℂ) := by
  fin_cases i
{cases}

"""
    return source


def vec(items):
    return "![" + ", ".join(str(a) for a in items) + "]"


def mat(rows):
    return vec(vec(row) for row in rows)


def matrix_rows(A):
    return [[int(value) for value in row] for row in A.tolist()]


def certificates(M, p, exponents, weights, targets, words=None):
    ds = divisors(M)
    index = M
    for ell in factorint(M):
        index = index // ell * (ell + 1)
    sturm_bound = index // 6
    assert index == 6 * sturm_bound
    cyclic = weights is None
    if cyclic and words is None:
        words = [[], [p]]
    max_word = max(map(prod, words)) if cyclic else 1
    precision = max(116, p * sturm_bound * max_word)
    jet_data = [eta_coefficients(ds, row, precision) for row in exponents]
    orders, eta_jets = map(list, zip(*jet_data))
    if cyclic:
        assert len(eta_jets) == 1
        limit = precision // max_word
        coefficients = []
        for word in words:
            row = eta_jets[0]
            for ell in reversed(word):
                row = hecke_coefficients(ell, row)
            coefficients.append(row[:limit + 1])
    else:
        limit = precision
        coefficients = (Matrix(weights) * Matrix(eta_jets)).tolist()
    s = len(coefficients)
    assert p * sturm_bound <= limit
    B = Matrix([row[:sturm_bound + 1] for row in coefficients])
    H = Matrix([hecke_coefficients(p, row)[:sturm_bound + 1] for row in coefficients])
    A = B.T.gauss_jordan_solve(H.T)[0]
    assert all(value.q == 1 for value in A)
    trace = (A * A).trace()
    assert trace > 0

    name = f"Source{M}T{p}"
    m = len(exponents)
    eta_module = "ResidualEta" if precision == 116 else "ResidualPackedEta"
    source = f"""import Paper60.SectionSeven.{eta_module}
import Paper60.SectionSeven.ResidualMatrix

/-! Generated by certificates/residual/generate.py. -/

namespace Paper60.SectionSeven.Residual.{name}

open CongruenceSubgroup TauCeti Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (L L_eq Jet chk mono coeffLin)
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def ds : List ℕ := {ds}
private def exponents (i : Fin {m}) (d : ℕ) : ℤ :=
  match d with
"""
    for j,d in enumerate(ds):
        source += f"  | {d} => {vec(row[j] for row in exponents)} i\n"
    source += f"""  | _ => 0

private def orders : Fin {m} → ℕ := {vec(orders)}

private theorem etaData (i : Fin {m}) : EtaData {M} (exponents i) (orders i) where
  weight := (show ∀ j : Fin {m}, (∑ d ∈ ({M} : ℕ).divisors, exponents j d) = 2 * 2 by
    decide +kernel) i
  first := (show ∀ j : Fin {m}, (∑ d ∈ ({M} : ℕ).divisors, (d : ℤ) * exponents j d) =
    24 * (orders j : ℤ) by decide +kernel) i
  second := (show ∀ j : Fin {m}, (24 : ℤ) ∣ ∑ d ∈ ({M} : ℕ).divisors,
    (({M} / d : ℕ) : ℤ) * exponents j d by decide +kernel) i
  positive := fun d hd ↦ (show ∀ (j : Fin {m}) (d : Fin ({M} + 1)), d.val ∈ ({M} : ℕ).divisors →
    0 < TauCeti.ModularForm.etaQuotientOrder {M} (exponents j) d.val by
      decide +kernel) i ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < {M})
        (Nat.dvd_of_mem_divisors hd))⟩ hd
  character := (show ∀ (j : Fin {m}) (d : Fin {M}), Nat.Coprime d {M} →
    (∏ δ ∈ ({M} : ℕ).divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^
      (exponents j δ % 2).toNat) = 1 by decide +kernel) i

"""
    if precision > 116:
        source += long_jet_check(ds, exponents, orders, eta_jets, precision, M)
    else:
        source += f"""private def etaJets : Fin {m} → Jet :=
  {vec(str(row) for row in eta_jets)}

private def etaQ (i : Fin {m}) (n : ℕ) : ℤ :=
  (etaJets i).getD n 0

private theorem checkedJets : ∀ i,
    chk (stepsFor ds (exponents i)) (mono (orders i)) = true ∧
    etaJet ds (exponents i) (orders i) = etaJets i := by
  decide +kernel

private theorem etaCoeff (i : Fin {m}) (n : ℕ) (hn : n ≤ 116) :
    coeffLin {M} n (etaForm (etaData i)) = (etaQ i n : ℂ) := by
  have hh := represents_etaJet (N := {M}) ds (exponents i) (orders i) (by decide) (by decide)
    (checkedJets i).1 n (by rw [L_eq]; omega)
  rw [(checkedJets i).2] at hh
  rw [coeff_etaForm, ← hh]
  rfl

"""
    if cyclic:
        source += f"""private def words : Fin {s} → List ℕ := {vec(str(word) for word in words)}

private noncomputable def family (i : Fin {s}) : SH (Gamma0 {M}) :=
  heckeWord (words i) (etaForm (etaData 0))

private def q (i : Fin {s}) : ℕ → ℤ :=
  heckeWordCoefficient (words i) (etaQ 0)

private theorem coeff_family (i : Fin {s}) (n : ℕ) (hn : n ≤ {limit}) :
    coeffLin {M} n (family i) = (q i n : ℂ) := by
  have good : ∀ j : Fin {s}, (words j).all (fun l ↦ decide (l.Prime ∧ l.Coprime {M})) =
    true := by decide +kernel
  have hw : ∀ j : Fin {s}, (words j).prod ≤ {max_word} := by decide
  exact coeff_heckeWord (words i) (etaForm (etaData 0)) (etaQ 0) (etaCoeff 0)
    (fun l hl ↦ of_decide_eq_true (List.all_eq_true.mp (good i) l hl)) n
    ((Nat.mul_le_mul hn (hw i)).trans (by decide))

"""
    else:
        source += f"""private def weights : Fin {s} → Fin {m} → ℤ :=
  {mat(weights)}

private noncomputable def family (i : Fin {s}) : SH (Gamma0 {M}) :=
  ∑ j : Fin {m}, (weights i j : ℂ) • etaForm (etaData j)

private def q (i : Fin {s}) (n : ℕ) : ℤ :=
  ∑ j : Fin {m}, weights i j * etaQ j n

private theorem coeff_family (i : Fin {s}) (n : ℕ) (hn : n ≤ {limit}) :
    coeffLin {M} n (family i) = (q i n : ℂ) := by
  simp [family, q, map_smul, smul_eq_mul, etaCoeff _ _ hn]

"""
    source += f"""private def A : Matrix (Fin {s}) (Fin {s}) ℤ :=
  {mat(matrix_rows(A))}

private theorem sturm : (Gamma0 {M}).index ≤ 6 * {sturm_bound} := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin {s}, ∀ n : Fin ({sturm_bound} + 1),
    heckeCoefficient {p} (q i) n = ∑ j : Fin {s}, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 {M} {p} (family i) = ∑ j : Fin {s}, (A j i : ℂ) • family j :=
  hecke_eq_of_jet sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A check

"""
    for N in targets:
        assert gcd(N, p) == 1
        d_all = divisors(N // M)
        k = next(k for k in range(1,len(d_all) + 1) if k * trace > (p + 1)**2)
        for d_list in combinations(d_all,k):
            raised = Matrix([[row[n // d] if n % d == 0 else 0 for n in range(limit + 1)]
                             for d in d_list for row in coefficients])
            cols = raised.rref()[1]
            if len(cols) == s * k:
                break
        else:
            raise ValueError(f"No independent degeneracy family at {N}")
        W = raised[:, cols].T.inv()
        scale = lcm(*(value.q for value in W))
        W *= scale
        assert all(value.q == 1 for value in W)
        assert W * raised[:, cols].T == scale * Matrix.eye(s*k)
        source += f"""theorem strictTrace{N} : HasStrictTrace {N} := by
  let ds : Fin {k} → ℕ := {vec(d_list)}
  let degrees : Fin {s*k} → ℕ := {vec(cols)}
  let leftInverse : Fin {k} → Fin {s} → Fin {s*k} → ℤ :=
    {vec(mat(matrix_rows(W[i*s:(i+1)*s,:])) for i in range(k))}
  exact strictTrace_of_degeneracy (M := {M}) (p := {p}) (B := {limit})
    (by decide) (by decide) family q coeff_family A action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := {scale})
    (by decide) (by decide +kernel) (by decide +kernel)

"""
    if (M,p) == (96,7):
        assert A == Matrix([[4]])
        initial = next(n for n, value in enumerate(coefficients[0]) if value)
        source += f"""theorem strictTrace288 : HasStrictTrace 288 := by
  let f := family 0
  have hf : f ≠ 0 := by
    intro hz
    have hc := coeff_family 0 {initial} (by decide)
    change coeffLin 96 {initial} f = (q 0 {initial} : ℂ) at hc
    rw [hz, map_zero] at hc
    exact (by decide : q 0 {initial} ≠ 0) (by exact_mod_cast hc.symm)
  have he : heckeGamma0 96 7 f = ((4 : ℝ) : ℂ) • f := by
    simpa [f, A, Fin.sum_univ_one] using action 0
  have hb := (Paper60.CharacterHeckeWork.Hecke1440.trace_sq_ge_of_two_eigen (N := 288)
    (show 36 ∣ 288 by decide) (show 96 ∣ 288 by decide) (p := 7) (by decide) (by decide)
    Paper60.CharacterHeckeWork.Hecke720.E36_ne_zero hf
    Paper60.CharacterHeckeWork.Hecke720.T36_E36_real he (by norm_num)).1
  refine ⟨7, by decide, by decide, ?_⟩
  apply Paper60.CharacterHeckeWork.ResidualTraceAssembly.strictTraceDelta_of_X0 (by decide)
  intro _ _
  rw [show (288 / 36 : ℕ).divisors.card = 4 by decide,
    show (288 / 96 : ℕ).divisors.card = 2 by decide] at hb
  norm_num at hb ⊢
  linarith

"""
    source += f"end Paper60.SectionSeven.Residual.{name}\n"
    (OUTPUT / f"Residual{name}.lean").write_text(source)
    return name


def main():
    level_to_module = {}
    module_names = []
    for (M,p), (exponents,weights,targets) in SOURCES.items():
        name = certificates(M, p, exponents, weights, targets)
        module_names.append(name)
        if (M,p) == (96,7):
            level_to_module[288] = name
        for N in targets:
            assert N not in level_to_module
            level_to_module[N] = name
    word_inputs = {key: ((2, 2), words, targets)
                   for key, (words, targets) in WORD_SOURCES.items()}
    word_inputs.update(COMPOSITE_WORD_SOURCES)
    for (M, p), (exponents, words, targets) in word_inputs.items():
        name = certificates(M, p, [exponents], None, targets, words=words)
        module_names.append(name)
        for N in targets:
            assert N not in level_to_module
            level_to_module[N] = name
    levels = sorted(level_to_module)
    imports = "\n".join(f"import Paper60.SectionSeven.Residual{name}" for name in module_names)
    cases = " | ".join("rfl" for _ in levels)
    proofs = "\n".join(f"  · exact Residual.{level_to_module[N]}.strictTrace{N}" for N in levels)
    (OUTPUT / "ResidualTrace.lean").write_text(f"""{imports}

/-! Explicit strict trace certificates at levels on the residual Section 7 list. -/

namespace Paper60.SectionSeven

/-- Residual levels verified using the eta quotient Hecke matrices. -/
def residualTraceLevels : List ℕ := {levels}

set_option maxHeartbeats 0 in
theorem residualTraceLevels_spec :
    residualTraceLevels.Nodup ∧ residualTraceLevels.length = {len(levels)} ∧
      residualTraceLevels ⊆ residualX0 := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (residualTraceLevels.all fun n ↦ decide (n ∈ residualX0)) = true := by
    decide +kernel
  exact fun n hn ↦ of_decide_eq_true (List.all_eq_true.mp h n hn)

/-- Each certified residual level has a good prime satisfying the strict
diamond-corrected trace bound on every intermediate modular curve. -/
theorem residualTrace {{N : ℕ}} (h : N ∈ residualTraceLevels) : HasStrictTrace N := by
  simp only [residualTraceLevels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {cases}
{proofs}

#print axioms residualTraceLevels_spec
#print axioms residualTrace

end Paper60.SectionSeven
""")


if __name__ == "__main__":
    main()
