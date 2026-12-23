import Paper60.SectionEight.ThirtyGenusThree
import Paper60.SectionEight.ThirtyImages

/-! # The genus-three curve X₀(30) and the normalizer at order 320 -/

namespace Paper60.SectionEight.Thirty

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Subgroup Paper60.Analytic ClaudeWork.DescentModular ThirtyCovers

noncomputable section

abbrev Z := Curve (gammaDelta 30 ⊤)

local instance : CompactSpace Z :=
  (gammaDelta 30 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Z :=
  (gammaDelta 30 ⊤).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_lower_field : TauCeti.genus ℂ (MeromorphicFunction Z) = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Z)).trans DiamondCovers.genus_x0_30)

theorem finite_lower_field : Finite (MeromorphicFunction Z ≃ₐ[ℂ] MeromorphicFunction Z) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_lower_field]; decide)

theorem finite_lower : Finite Lower := by
  have := finite_lower_field
  exact Finite.of_injective _ (PlaceStab.autField (X := Z)).injective
attribute [local instance] finite_aut finite_lower finite_lower_field

theorem eight_dvd_base : 8 ∣ Nat.card Lower :=
  eight_dvd_lower.trans lowerDescent.range.card_subgroup_dvd_card

theorem five_not_dvd_base : ¬ 5 ∣ Nat.card Lower :=
  ThirtyGenusThree.five_not_dvd genus_lower_field eight_dvd_base

theorem five_not_dvd_normalizer : ¬ 5 ∣ Nat.card N := by
  rw [card_N]
  intro hd
  have h := (show Nat.Prime 5 by decide).dvd_mul.mp hd
  exact five_not_dvd_base ((h.resolve_left (by decide)).trans
    fullDescent.range.card_subgroup_dvd_card)

/-- If the full group has order 320, exactly 16 base automorphisms lift
and the four diamonds have five distinct conjugates as a subgroup. -/
theorem normalizer_of_320 (h : Nat.card G = 320) :
    Nat.card N = 64 ∧ Nat.card fullDescent.range = 16 ∧ N.index = 5 := by
  have hd := sixty_four_dvd_normalizer (by rw [h]; decide)
  have he := N.index_mul_card
  have hv := N.card_subgroup_dvd_card
  rw [h] at he hv
  have h5 := five_not_dvd_normalizer
  have hb := Nat.le_of_dvd (by decide : 0 < 320) hv
  have hp := Nat.card_pos (α := N)
  have hn : Nat.card N = 64 := by
    have hc : ∀ i < 321, i ∣ 320 → 64 ∣ i → ¬ 5 ∣ i → i = 64 := by decide +kernel
    exact hc _ (by omega) hv hd h5
  rw [hn] at he
  have := card_N
  exact ⟨hn, by omega, by omega⟩

end
end Paper60.SectionEight.Thirty
