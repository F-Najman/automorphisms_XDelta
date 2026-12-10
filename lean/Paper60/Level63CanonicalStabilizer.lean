import Paper60.Level63CanonicalGenerators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! An invertible matrix preserving a finite-dimensional span of quadrics
preserves their common zero locus in both directions. -/

namespace Paper60.Level63.CanonicalGenerators

open Matrix
open scoped Matrix MatrixGroups

abbrev MatC := Matrix (Fin 9) (Fin 9) ℂ

noncomputable section

def formSpan : Submodule ℂ MatC :=
  Submodule.span ℂ (Set.range quadric)

private def transport (A : GL (Fin 9) ℂ) : MatC ≃ₗ[ℂ] MatC where
  toFun Q := (A : MatC) * Q * (A : MatC)ᵀ
  invFun Q := (↑A⁻¹ : MatC) * Q * (↑A⁻¹ : MatC)ᵀ
  left_inv Q := by
    have h : (↑A⁻¹ : MatC) * (A : MatC) = 1 := A.inv_val
    calc
      _ = ((↑A⁻¹ : MatC) * (A : MatC)) * Q * ((A : MatC)ᵀ * (↑A⁻¹ : MatC)ᵀ) := by
        noncomm_ring
      _ = Q := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one, one_mul, mul_one]
  right_inv Q := by
    have h : (A : MatC) * (↑A⁻¹ : MatC) = 1 := A.val_inv
    calc
      _ = ((A : MatC) * (↑A⁻¹ : MatC)) * Q * ((↑A⁻¹ : MatC)ᵀ * (A : MatC)ᵀ) := by
        noncomm_ring
      _ = Q := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one, one_mul, mul_one]
  map_add' Q W := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Q := by simp

private def evaluateAt (x : Fin 9 → ℂ) : MatC →ₗ[ℂ] ℂ where
  toFun Q := (x ᵥ* Q) ⬝ᵥ x
  map_add' Q W := by simp [Matrix.vecMul_add, add_dotProduct]
  map_smul' c Q := by simp [Matrix.vecMul_smul, smul_dotProduct]

private theorem onCone_iff (x : Fin 9 → ℂ) : onCone x ↔ formSpan ≤ (evaluateAt x).ker := by
  rw [formSpan, Submodule.span_le, Set.range_subset_iff]
  rfl

private theorem evaluateAt_transport (A : GL (Fin 9) ℂ) (x : Fin 9 → ℂ) (Q : MatC) :
    evaluateAt (x ᵥ* (A : MatC)) Q = evaluateAt x (transport A Q) := by
  change (((x ᵥ* (A : MatC)) ᵥ* Q) ⬝ᵥ (x ᵥ* (A : MatC))) =
    (x ᵥ* ((A : MatC) * Q * (A : MatC)ᵀ)) ⬝ᵥ x
  nth_rw 2 [← Matrix.mulVec_transpose (A : MatC) x]
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, mul_assoc]

/-- An invertible transformation sending each released form into their span
stabilizes the common zero locus in both directions. -/
theorem onCone_mul_iff_of_transports (A : GL (Fin 9) ℂ)
    (h : ∀ q, (A : MatC) * quadric q * (A : MatC)ᵀ ∈ formSpan) (x : Fin 9 → ℂ) :
    onCone (x ᵥ* (A : MatC)) ↔ onCone x := by
  have he : formSpan.map (transport A).toLinearMap = formSpan := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [formSpan, Submodule.map_span_le]
      intro Q hQ
      obtain ⟨q, rfl⟩ := hQ
      exact h q
    · exact (LinearEquiv.finrank_map_eq (transport A) formSpan).symm.le
  rw [onCone_iff, onCone_iff]
  nth_rw 2 [← he]
  constructor
  · intro hx Q hQ
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hQ
    exact (evaluateAt_transport A x P).symm.trans (hx hP)
  · intro hx Q hQ
    exact (evaluateAt_transport A x Q).trans
      (hx (Submodule.mem_map.mpr ⟨Q, hQ, rfl⟩))

theorem mem_formSpan_of_certificate (Q : MatC) (c : Fin 21 → ℂ)
    (h : (denominator : ℂ) • Q = ∑ q, c q • quadric q) : Q ∈ formSpan := by
  apply (formSpan.smul_mem_iff (show (denominator : ℂ) ≠ 0 by norm_num [denominator])).mp
  rw [h]
  exact Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

end
end Paper60.Level63.CanonicalGenerators
