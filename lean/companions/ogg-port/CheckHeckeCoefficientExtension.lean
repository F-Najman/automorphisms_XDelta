import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll

/-! Extension of constants in the two arithmetic Fourier-field degeneracy maps. -/

set_option autoImplicit false

namespace Paper60.OggHecke

open ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

noncomputable section

variable (ι : ℚbar →ₐ[ℚ] ℂ)
variable (K : IntermediateField ℚ (LaurentSeries ℚ))

private theorem coeffMap_mem_complex {x : LaurentSeries ℚbar}
    (hx : x ∈ laurentBaseChange ℚbar K) :
    coeffMap ι.toRingHom x ∈ laurentBaseChange ℂ K := by
  rw [mem_laurentBaseChange_iff] at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [algebraMap_laurentSeries_eq_single, coeffMap_single, ← algebraMap_laurentSeries_eq_single]
        exact (laurentBaseChange ℂ K).algebraMap_mem _
      · have hι : ι.toRingHom.comp (algebraMap ℚ ℚbar) = algebraMap ℚ ℂ :=
          RingHom.ext ι.commutes
        rw [coeffEmb, coeffMap_coeffMap, hι]
        exact coeffEmb_mem_laurentBaseChange ℂ hz
  | one => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | neg x _ hx => simpa only [map_neg] using neg_mem hx
  | inv x _ hx => simpa only [map_inv₀] using inv_mem hx
  | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy

/-- The arithmetic Fourier field embeds into the complex Fourier field by applying `ι`
to its Laurent coefficients. -/
def complexFourierEmbedding : ↥(laurentBaseChange ℚbar K) →+* ↥(laurentBaseChange ℂ K) where
  toFun x := ⟨coeffMap ι.toRingHom x, coeffMap_mem_complex ι K x.2⟩
  map_one' := Subtype.ext (map_one (coeffMap ι.toRingHom))
  map_mul' x y := Subtype.ext (map_mul (coeffMap ι.toRingHom) (x : LaurentSeries ℚbar) y)
  map_zero' := Subtype.ext (map_zero (coeffMap ι.toRingHom))
  map_add' x y := Subtype.ext (map_add (coeffMap ι.toRingHom) (x : LaurentSeries ℚbar) y)

@[simp]
theorem complexFourierEmbedding_coe (x : laurentBaseChange ℚbar K) :
    (complexFourierEmbedding ι K x : LaurentSeries ℂ) = coeffMap ι.toRingHom x := rfl

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "F" => xHFunctionField M H
local notation "Ftop" => xHTopFunctionFieldC ℚ M H (M * ℓ)

omit [NeZero M] [Fact ℓ.Prime] in
/-- The native forgetful pullback commutes with the extension of Fourier coefficients. -/
theorem complexFourierEmbedding_heckeAlpha
    (x : laurentBaseChange ℚbar F) :
    complexFourierEmbedding ι Ftop (heckeAlphaHBar ℚbar M H ℓ x) =
      heckeAlphaHBar ℂ M H ℓ (complexFourierEmbedding ι F x) := by
  apply Subtype.ext
  simp only [complexFourierEmbedding_coe, coe_heckeAlphaHBar]

private theorem coeffMap_qExpand (x : LaurentSeries ℚbar) :
    coeffMap ι.toRingHom (qExpand ℚbar ℓ x) = qExpand ℂ ℓ (coeffMap ι.toRingHom x) := by
  ext k
  by_cases hk : (ℓ : ℤ) ∣ k
  · obtain ⟨m, hm⟩ := hk
    rw [hm, coeffMap_coeff, qExpand_coeff_mul, qExpand_coeff_mul, coeffMap_coeff]
  · rw [coeffMap_coeff, qExpand_coeff_of_not_dvd ℓ _ hk, qExpand_coeff_of_not_dvd ℓ _ hk, map_zero]

/-- The native scaling pullback also commutes with the extension of Fourier coefficients. -/
theorem complexFourierEmbedding_heckeBeta
    (x : laurentBaseChange ℚbar F) :
    complexFourierEmbedding ι Ftop (heckeBetaHBar ℚbar M H ℓ x) =
      heckeBetaHBar ℂ M H ℓ (complexFourierEmbedding ι F x) := by
  have hβ : HeckeBetaHDefined M H ℓ :=
    ((heckeDiamondInputsHAll M H).heckeInputsHAlong ℓ Fact.out).betaHDefined
  apply Subtype.ext
  rw [complexFourierEmbedding_coe, coe_heckeBetaHBar M H ℓ hβ,
    coe_heckeBetaHBar M H ℓ hβ, complexFourierEmbedding_coe]
  exact coeffMap_qExpand ι ℓ x

#print axioms complexFourierEmbedding_heckeAlpha
#print axioms complexFourierEmbedding_heckeBeta

end
end Paper60.OggHecke
