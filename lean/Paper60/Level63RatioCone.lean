import Paper60.Level63WordRelations
import Paper60.Level63CanonicalForms
import Paper60.Level63CuspRatios

/-! The released quadrics vanish on the actual meromorphic coordinate functions. -/

namespace Paper60.Level63.CanonicalQExpansion

open TauCeti TauCeti.RiemannSurface Matrix
open Subgroup.CompactifiedQuotient
open scoped Matrix BigOperators UpperHalfPlane

private theorem ratio_values_quadric (q : Fin 21) (τ : ℍ) :
    let v : Fin 9 → ℂ := fun i ↦ coordinate i τ / etaCuspForm 0 τ
    (v ᵥ* CanonicalGenerators.quadric q) ⬝ᵥ v = 0 := by
  have h := coordinate_values_onCone τ q
  change (((fun i ↦ coordinate i τ) : Fin 9 → ℂ) ᵥ* CanonicalGenerators.quadric q) ⬝ᵥ
    (fun i ↦ coordinate i τ) = 0 at h
  dsimp only
  simp only [div_eq_inv_mul]
  change ((etaCuspForm 0 τ)⁻¹ • (fun i ↦ coordinate i τ)) ᵥ*
      CanonicalGenerators.quadric q ⬝ᵥ ((etaCuspForm 0 τ)⁻¹ • (fun i ↦ coordinate i τ)) = 0
  rw [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, h, smul_zero, smul_zero]

/-- Dividing the actual cusp-form coordinates by the first eta quotient
still satisfies every released quadric in the meromorphic function field. -/
theorem ratioCoord_onCone : onConeOver (fun i ↦ etaCuspRatio (coordinate i)) := by
  intro q
  let R := MeromorphicFunction (Analytic.Curve (gammaDelta 63 delta63))
  let x : Fin 9 → R := fun i ↦ etaCuspRatio (coordinate i)
  let A := CanonicalGenerators.quadric q
  let F : R := (x ᵥ* A.map (algebraMap ℂ R)) ⬝ᵥ x
  change F = 0
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient (0 : R).continuous (by
    rintro _ ⟨p, rfl⟩
    refine Quotient.inductionOn p ?_
    intro τ
    let z : Analytic.Curve (gammaDelta 63 delta63) := ofQuotient (Quotient.mk _ τ)
    let v : Fin 9 → ℂ := fun i ↦ coordinate i τ / etaCuspForm 0 τ
    have vx (i : Fin 9) : x i z = (v i : OnePoint ℂ) :=
      etaCuspRatio_apply_ofQuotient (coordinate i) τ
    have VA (j : Fin 9) :
        (x ᵥ* A.map (algebraMap ℂ R)) j z = ((v ᵥ* A) j : OnePoint ℂ) := by
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
      exact MeromorphicFunction.sum_apply_of_eq_coe fun i _ ↦
        MeromorphicFunction.mul_apply_of_eq_coe (vx i)
          (congrFun (MeromorphicFunction.coe_algebraMap (A i j)) z)
    have vf : F z = ((((v ᵥ* A) ⬝ᵥ v) : ℂ) : OnePoint ℂ) := by
      change ((x ᵥ* A.map (algebraMap ℂ R)) ⬝ᵥ x) z = _
      simp only [dotProduct]
      exact MeromorphicFunction.sum_apply_of_eq_coe fun j _ ↦
        MeromorphicFunction.mul_apply_of_eq_coe (VA j) (vx j)
    change F z = (0 : R) z
    rw [vf, ratio_values_quadric q τ]
    exact (congrFun MeromorphicFunction.coe_zero z).symm))

end Paper60.Level63.CanonicalQExpansion
