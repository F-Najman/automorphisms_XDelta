import ArithmeticDescent
import Theorems.Thm_ModularCurve_qExpFunctionFieldC_gammaH_sup_adjoin_qExpand_jqModC_eq_qExpFunctionFieldC_gammaH_inf_gamma0_of_not_dvd

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge Paper60.OggHecke
open ModularCurve AlgebraicCurve
open scoped Classical

noncomputable section
namespace Paper60.Weighted

open private coeffEmb_qExpandH from Definitions.Def_ModularCurve_XHHeckeOperator

variable (L : Type) [Field L] [Algebra ℚ L] {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]
    {Δ : Subgroup (ZMod N)ˣ}
local notation "F" => xHFunctionField N Δ
local notation "Ft" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)
local notation "Fb" => laurentBaseChange L F
local notation "T" => laurentBaseChange L Ft

theorem source_le (hg : ¬ ℓ ∣ N) (E : IntermediateField L (LaurentSeries L))
    (ha : ∀ x : Fb, x.val ∈ E) (hb : ∀ x : Fb, qExpand L ℓ x.val ∈ E) : T ≤ E := by
  let S := E.toSubfield.comap (coeffEmb L)
  let A : IntermediateField ℚ (LaurentSeries ℚ) :=
    S.toIntermediateField (fun q => by
      have h := map_ratCast (algebraMap ℚ (LaurentSeries ℚ)) q
      rw [Rat.cast_id] at h
      rw [h]
      exact SubfieldClass.ratCast_mem S q)
  have h : Ft ≤ A := by
    have hn : ((N * ℓ : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (NeZero.ne N) (Fact.out : ℓ.Prime).ne_zero)
    rw [xHTopFunctionFieldC, ← qExpFunctionFieldC_gammaH_sup_adjoin_qExpand_jqModC_eq_qExpFunctionFieldC_gammaH_inf_gamma0_of_not_dvd ℚ N ℓ hn hg Δ]
    apply sup_le
    · intro x hx
      exact ha ⟨coeffEmb L x, coeffEmb_mem_laurentBaseChange L (F₀ := F) hx⟩
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      change coeffEmb L (qExpand ℚ ℓ (jqModC ℚ)) ∈ E
      rw [coeffEmb_qExpandH]
      have hj : jqModC ℚ ∈ F := intFormRatiosC_subset ℚ _ (jqModC_mem_intFormRatiosC ℚ _)
      exact hb ⟨_,coeffEmb_mem_laurentBaseChange L hj⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

end Paper60.Weighted
