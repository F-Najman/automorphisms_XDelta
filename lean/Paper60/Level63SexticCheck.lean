import Paper60.Level63SexticReduction
import Paper60.Level63SexticCoefficients

/-! The exact sparse identities that certify preservation of the quotient pencil.
The evaluation theorem is valid over any field extension of the complex coefficients. -/

namespace Paper60.Level63.QuotientPencil

open SexticReduction CanonicalGenerators CanonicalOrbit MvPolynomial
open scoped BigOperators Matrix MatrixGroups

abbrev Polynomial8 := List (Exponent × Coeff8)

def sparse8Value {K : Type*} [Field K] [CharZero K] (t : K) (x : Fin 9 → K)
    (p : Polynomial8) : K :=
  (p.map fun (e,c) ↦ coeffEval t c * mono x e).sum

private theorem value8_flatMap {K : Type*} [Field K] [CharZero K] {ι : Type*}
    (t : K) (x : Fin 9 → K) (s : List ι) (f : ι → Polynomial8) :
    sparse8Value t x (s.flatMap f) = (s.map fun i ↦ sparse8Value t x (f i)).sum := by
  induction s with
  | nil => rfl
  | cons h ts ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp [sparse8Value]

private theorem value8_sum_finRange {ι : ℕ} {K : Type*} [AddCommMonoid K] (f : Fin ι → K) :
    ((List.finRange ι).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private def key (e : Exponent) : ℕ := ∑ i : Fin 9, e i * 7 ^ i.val

private def addTerm (v : Exponent × Coeff8) : Polynomial8 → Polynomial8
  | [] => if v.2 = 0 then [] else [v]
  | u :: us =>
      if v.2 = 0 then u :: us
      else if v.1 = u.1 then
        let c := cacheCoeffs (v.2 + u.2)
        if c = 0 then us else (u.1, c) :: us
      else if key v.1 < key u.1 then v :: u :: us
      else u :: addTerm v us

def normalize8 (p : Polynomial8) : Polynomial8 := p.foldr addTerm []

private theorem value8_addTerm {K : Type*} [Field K] [CharZero K] (t : K) (x : Fin 9 → K)
    (v : Exponent × Coeff8) (p : Polynomial8) :
    sparse8Value t x (addTerm v p) = coeffEval t v.2 * mono x v.1 + sparse8Value t x p := by
  have coeff_zero : coeffEval t 0 = 0 := by simp [coeffEval]
  induction p with
  | nil => simp only [addTerm]; split <;> simp_all [sparse8Value]
  | cons u us ih =>
    simp only [addTerm]
    split
    · simp_all [sparse8Value]
    next hu =>
      split
      next he =>
        have he' : mono x v.1 = mono x u.1 := congrArg (mono x) he
        rw [cacheCoeffs_eq]
        split
        next hz =>
          have hz' : coeffEval t v.2 + coeffEval t u.2 = 0 := by
            rw [← coeffEval_add, hz, coeff_zero]
          change sparse8Value t x us = coeffEval t v.2 * mono x v.1 +
            (coeffEval t u.2 * mono x u.1 + sparse8Value t x us)
          rw [he']
          linear_combination -(mono x u.1) * hz'
        · simp [sparse8Value, he', add_mul, add_assoc]
      · split
        · rfl
        · change coeffEval t u.2 * mono x u.1 + sparse8Value t x (addTerm v us) =
            coeffEval t v.2 * mono x v.1 +
              (coeffEval t u.2 * mono x u.1 + sparse8Value t x us)
          rw [ih]
          ac_rfl

theorem value8_normalize {K : Type*} [Field K] [CharZero K] (t : K) (x : Fin 9 → K)
    (p : Polynomial8) : sparse8Value t x (normalize8 p) = sparse8Value t x p := by
  induction p with
  | nil => rfl
  | cons u us ih =>
    change sparse8Value t x (addTerm u (normalize8 us)) = _
    rw [value8_addTerm, ih]
    rfl

def unitExponent (j : Fin 9) : Exponent := fun i ↦ if i = j then 1 else 0

@[simp] private theorem mono_unitExponent {K : Type*} [CommMonoid K] (x : Fin 9 → K) (j : Fin 9) :
    mono x (unitExponent j) = x j := by
  simp [mono, unitExponent, pow_ite]

private def liftScaled (c : Coeff8) (p : Sparse) : Polynomial8 :=
  p.map fun (e,d) ↦ (e, cacheCoeffs fun r ↦ d * c r)

private theorem value8_liftScaled {K : Type*} [Field K] [CharZero K] (t : K) (x : Fin 9 → K)
    (c : Coeff8) (p : Sparse) :
    sparse8Value t x (liftScaled c p) = coeffEval t c * sparseValue x p := by
  induction p with
  | nil => simp [liftScaled, sparse8Value, sparseValue]
  | cons u us ih =>
    change coeffEval t (cacheCoeffs fun r ↦ u.2 * c r) * mono x u.1 +
      sparse8Value t x (liftScaled c us) = coeffEval t c *
        ((u.2 : K) * mono x u.1 + sparseValue x us)
    rw [cacheCoeffs_eq, coeffEval_scale, ih]
    ring

/-- Multiply by a linear form. Each single-variable multiplication is reduced immediately,
keeping the output in the span of standard monomials throughout an overridden replay. -/
def mulLinear (budget : ℕ) (p : Polynomial8) (l : Fin 9 → Coeff8) : Polynomial8 :=
  normalize8 (p.flatMap fun (e,c) ↦ (List.finRange 9).flatMap fun j ↦
    if l j = 0 then []
    else liftScaled (coeffMul c (l j)) (reduceMonomial budget (e + unitExponent j)))

theorem value8_mulLinear {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (t : K) (ht : rootEquation t) (x : Fin 9 → K) (hx : onConeOver x)
    (budget : ℕ) (p : Polynomial8) (l : Fin 9 → Coeff8) :
    sparse8Value t (x ∘ projectionCoordinates) (mulLinear budget p l) =
      sparse8Value t (x ∘ projectionCoordinates) p *
        ∑ j : Fin 9, (x ∘ projectionCoordinates) j * coeffEval t (l j) := by
  let y := x ∘ projectionCoordinates
  change sparse8Value t y (mulLinear budget p l) = _
  rw [mulLinear, value8_normalize, value8_flatMap]
  unfold sparse8Value at *
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  change sparse8Value t y ((List.finRange 9).flatMap fun j ↦
    if l j = 0 then []
    else liftScaled (coeffMul u.2 (l j)) (reduceMonomial budget (u.1 + unitExponent j))) = _
  rw [value8_flatMap, value8_sum_finRange]
  have hred (e : Exponent) : sparseValue y (reduceMonomial budget e) = mono y e :=
    value_reduceMonomial x hx budget e
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : l j = 0
    · simp [hj, coeffEval, sparse8Value]
    · rw [ite_eq_right hj, value8_liftScaled, hred, mono_add, mono_unitExponent,
        coeffEval_coeffMul t ht]
      ring

/-- Evaluate a product of linear forms by successive graded sparse reductions. -/
def monomialProduct (budget : ℕ) (c : Coeff8) : List (Fin 9 → Coeff8) → Polynomial8
  | [] => [(0,c)]
  | l :: ls => mulLinear budget (monomialProduct budget c ls) l

private theorem value8_monomialProduct {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (t : K) (ht : rootEquation t) (x : Fin 9 → K) (hx : onConeOver x)
    (budget : ℕ) (c : Coeff8) (ls : List (Fin 9 → Coeff8)) :
    sparse8Value t (x ∘ projectionCoordinates) (monomialProduct budget c ls) =
    coeffEval t c * (ls.map fun l ↦ ∑ j : Fin 9, (x ∘ projectionCoordinates) j * coeffEval t (l j)).prod := by
  induction ls with
  | nil => simp [monomialProduct, sparse8Value, mono]
  | cons l ls ih =>
    rw [monomialProduct, value8_mulLinear t ht x hx, ih, List.map_cons, List.prod_cons]
    ring

/-- The sparse degree-six section after substituting the supplied linear forms. -/
def substitution (budget : ℕ) (a : Fin 31 → ℤ × (Fin 6 → Fin 9))
    (column : Fin 9 → Fin 9 → Coeff8) (c : Coeff8) : Polynomial8 :=
  normalize8 ((List.finRange 31).flatMap fun r ↦ monomialProduct budget
    (fun j ↦ (a r).1 * c j) (List.ofFn fun i : Fin 6 ↦ column ((a r).2 i)))

theorem value8_substitution {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (t : K) (ht : rootEquation t) (x : Fin 9 → K) (hx : onConeOver x)
    (budget : ℕ) (a : Fin 31 → ℤ × (Fin 6 → Fin 9))
    (column : Fin 9 → Fin 9 → Coeff8) (c : Coeff8) :
    sparse8Value t (x ∘ projectionCoordinates) (substitution budget a column c) =
    coeffEval t c * aeval (fun k ↦ ∑ j : Fin 9, (x ∘ projectionCoordinates) j *
      coeffEval t (column k j)) (form a) := by
  rw [substitution, value8_normalize, value8_flatMap, value8_sum_finRange]
  simp_rw [value8_monomialProduct t ht x hx, coeffEval_scale, List.map_ofFn, List.prod_ofFn]
  simp only [form, map_sum, map_mul, map_prod, MvPolynomial.aeval_X,
    map_intCast, Finset.mul_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

end Paper60.Level63.QuotientPencil
