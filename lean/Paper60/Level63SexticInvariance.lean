import Paper60.Level63SexticCheck

/-! Concrete certificate statements for the two generators and the two quotient sections. -/

namespace Paper60.Level63.QuotientPencil

open CanonicalGenerators CanonicalOrbit MvPolynomial
open scoped BigOperators Matrix MatrixGroups

abbrev M (R : Type*) := Matrix (Fin 9) (Fin 9) R

def sectionTerms : Fin 2 → Fin 31 → ℤ × (Fin 6 → Fin 9) :=
  ![numeratorTerms, denominatorTerms]

def generatorColumn (a : Fin 2) (j i : Fin 9) : Coeff8 :=
  fun r ↦ (![coefficients₁, coefficients₂] a (projectionCoordinates i) j r : ℚ)

def identityColumn (j i : Fin 9) : Coeff8 :=
  coeffOfRat (if projectionCoordinates i = j then 1 else 0)

def multiplier8 (a : Fin 2) : Coeff8 := fun r ↦ (multiplierCoeffs a r : ℚ)

/-- This exact rational comparison is sufficient for the two sections in any field. -/
def ExactSubstitutionCheck (budget : ℕ) (a b : Fin 2) : Prop :=
  substitution budget (sectionTerms b) (generatorColumn a) (coeffOfRat 1) =
    substitution budget (sectionTerms b) identityColumn (multiplier8 a)

instance (budget : ℕ) (a b : Fin 2) : Decidable (ExactSubstitutionCheck budget a b) := by
  unfold ExactSubstitutionCheck
  infer_instance

private theorem coeffEval_algMap {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (c : Coeff8) : coeffEval (algebraMap ℂ K z) c = algebraMap ℂ K (coeffEval z c) := by
  simp [coeffEval, map_sum, map_mul, map_pow, map_ratCast]

/-- A successful rational certificate gives the exact common character of the sextic
sections after evaluation at any point of the released cone. -/
theorem semiInvariant_of_check {K : Type*} [Field K] [Algebra ℂ K]
    (x : Fin 9 → K) (hx : onConeOver x) (a b : Fin 2) (budget : ℕ)
    (h : ExactSubstitutionCheck budget a b) :
    aeval (x ᵥ* ((complexGenerator a : M ℂ).map (algebraMap ℂ K))) (form (sectionTerms b)) =
      algebraMap ℂ K (multiplier a) * aeval x (form (sectionTerms b)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let f := algebraMap ℂ K
  have hr : rootEquation (f z) := by
    unfold rootEquation at *
    have he := congrArg f z_rootEquation
    simpa [f, rootEquation, map_ofNat] using he
  have he := congrArg (sparse8Value (f z) (x ∘ projectionCoordinates)) h
  rw [value8_substitution (f z) hr x hx, value8_substitution (f z) hr x hx,
    coeffEval_coeffOfRat, Rat.cast_one, one_mul] at he
  have h₁ (j : Fin 9) :
      (∑ i : Fin 9, (x ∘ projectionCoordinates) i * coeffEval (f z) (generatorColumn a j i)) =
        (x ᵥ* ((complexGenerator a : M ℂ).map f)) j := by
    let e := projectionCoordinatePerm
    change (∑ i : Fin 9, x (e i) * coeffEval (f z) (generatorColumn a j i)) = _
    have hcoeff (i : Fin 9) :
        coeffEval (f z) (generatorColumn a j i) = f ((complexGenerator a : M ℂ) (e i) j) := by
      rw [coeffEval_algMap]
      apply congrArg f
      fin_cases a <;> simp [generatorColumn, coeffEval, complexGenerator, pair, gen₁, gen₂,
        CanonicalGenerators.eval, e, projectionCoordinatePerm]
    simp_rw [hcoeff]
    exact Equiv.sum_comp e (fun i ↦ x i * f ((complexGenerator a : M ℂ) i j))
  have h₂ (j : Fin 9) :
      (∑ i : Fin 9, (x ∘ projectionCoordinates) i * coeffEval (f z) (identityColumn j i)) = x j := by
    let e := projectionCoordinatePerm
    have h (i : Fin 9) : coeffEval (f z) (identityColumn j i) =
        if e i = j then (1 : K) else 0 := by
      simp only [identityColumn, coeffEval_coeffOfRat]
      change ((if e i = j then (1 : ℚ) else 0 : ℚ) : K) = _
      split <;> simp
    simp_rw [h]
    change (∑ i : Fin 9, x (e i) * if e i = j then (1 : K) else 0) = x j
    rw [Equiv.sum_comp e (fun i ↦ x i * if i = j then (1 : K) else 0)]
    simp [mul_ite]
  have hμ : coeffEval (f z) (multiplier8 a) = f (multiplier a) := by
    rw [coeffEval_algMap]
    congr 1
  simp_rw [h₁, h₂, hμ] at he
  exact he

end Paper60.Level63.QuotientPencil
