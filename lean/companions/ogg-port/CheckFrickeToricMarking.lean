import CheckPaper60DiamondNormalization

/-! The Fricke matrix sends the toric marking to the non-toric lattice marking. -/

set_option autoImplicit false

namespace Paper60.OggPort

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

noncomputable section

variable (N : ℕ) [NeZero N] (τ : ℍ)
variable (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0])

private theorem frickeMarking_denom_ne_zero : (N : ℂ) * (τ : ℂ) ≠ 0 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  exact mul_ne_zero hn τ.ne_zero

include hW

private theorem frickeMarking_smul : ((W • τ : ℍ) : ℂ) = -1 / ((N : ℂ) * τ) := by
  rw [coe_smul_of_det_pos (by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hW, Matrix.det_fin_two_of]
    have hp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    simpa using hp)]
  simp [num, denom, hW]

private theorem frickeMarking_map_lattice :
    (PeriodPair.ofTau (W • τ)).lattice.map (LinearMap.mulLeft ℤ ((N : ℂ) * τ)) =
      (PeriodPair.ofTau (ModularForm.heckeDiagMatrix N • τ)).lattice := by
  rw [PeriodPair.ofTau_lattice, PeriodPair.ofTau_lattice, Submodule.map_span, Set.image_pair,
    frickeMarking_smul N τ W hW, ModularForm.coe_heckeDiagMatrix_smul (NeZero.ne N)]
  let t := (N : ℂ) * τ
  change Submodule.span ℤ {t * (-1 / t), t * 1} = Submodule.span ℤ {t, 1}
  have ht : t ≠ 0 := frickeMarking_denom_ne_zero N τ
  have he : t * (-1 / t) = -1 := by rw [← mul_div_assoc, mul_neg_one, neg_div, div_self ht]
  rw [he, mul_one]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact neg_mem (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp [Set.mem_singleton_iff.mp hx])
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx, ← neg_neg (1 : ℂ)]
      exact neg_mem (Submodule.subset_span (by simp))

/-- Multiplication by `Nτ` identifies the Fricke torus with the torus of parameter `Nτ`. -/
def frickeMarkingTorusEquiv :
    normalizedTorus (W • τ) ≃ₗ[ℤ] normalizedTorus (ModularForm.heckeDiagMatrix N • τ) := by
  let t := (N : ℂ) * τ
  let L := (PeriodPair.ofTau (W • τ)).lattice
  let L' := (PeriodPair.ofTau (ModularForm.heckeDiagMatrix N • τ)).lattice
  let f := LinearMap.mulLeft ℤ t
  have ht : t ≠ 0 := frickeMarking_denom_ne_zero N τ
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ ht h
  have hm : L.map f = L' := frickeMarking_map_lattice N τ W hW
  refine LinearEquiv.ofBijective (L.mapQ L' f (Submodule.map_le_iff_le_comap.mp hm.le)) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, ← hm, Submodule.comap_map_eq_of_injective hf]
    exact le_antisymm (Submodule.map_le_iff_le_comap.mpr (by rw [← LinearMap.ker, Submodule.ker_mkQ]))
      bot_le
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨Submodule.Quotient.mk (t⁻¹ * y), ?_⟩
    change Submodule.Quotient.mk (t * (t⁻¹ * y)) = Submodule.Quotient.mk y
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- On the torus of parameter `Nτ`, the Fricke image of `[1/N]` is `[τ]`,
the marking whose multiplicative parameter is `q`. -/
theorem frickeMarkingTorusEquiv_mark :
    frickeMarkingTorusEquiv N τ W hW (normalizedMark N (W • τ)) =
      Submodule.Quotient.mk (τ : ℂ) := by
  change Submodule.Quotient.mk (((N : ℂ) * τ) * (1 / (N : ℂ))) = Submodule.Quotient.mk (τ : ℂ)
  congr 1
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hn]

#print axioms frickeMarkingTorusEquiv_mark

end
end Paper60.OggPort
