import Paper60.SectionEight.ThirtyOdd
import Paper60.SectionEight.Central48Bounds

/-! # The lower double cover at level 30

The squares of the modular automorphisms of the genus-five curve generate
the lower deck group. A bound for the liftable group on X₀(30) therefore
bounds the modular normalizer, allowing the genus-five Sylow argument.
-/

namespace Paper60.SectionEight.Thirty

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Subgroup Paper60.Analytic ClaudeWork.DescentModular ThirtyCovers

noncomputable section

abbrev Y := Curve (gammaDelta 30 D)
abbrev B := DiamondDeck.group (le_top : D ≤ ⊤)
abbrev R := DiamondDeck.norm (le_top : D ≤ ⊤)
abbrev lowerDescent := DiamondDeck.descent (le_top : D ≤ ⊤) cover_lower.2

local instance : CompactSpace Y :=
  (gammaDelta 30 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  (gammaDelta 30 D).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_middle_field : TauCeti.genus ℂ (MeromorphicFunction Y) = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans genus_middle)

theorem finite_middle_field : Finite (MeromorphicFunction Y ≃ₐ[ℂ] MeromorphicFunction Y) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_middle_field]; decide)

theorem finite_middle : Finite Middle := by
  have := finite_middle_field
  exact Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut finite_middle finite_middle_field

theorem card_B : Nat.card B = 2 :=
  (DiamondDeck.card_group _ cover_lower.2).trans cover_lower.1

theorem square_lower {v : Middle} (hv : v ∈ U) : v ^ 2 ∈ B := by
  obtain ⟨m, rfl⟩ := hv
  rw [← map_pow]
  intro y
  obtain ⟨x, rfl⟩ := forget_surjective hD y
  change forget (le_top : D ≤ ⊤) (descend (inclusion M_le_C (m ^ 2)) (forget hD x)) = _
  rw [← DiamondDeck.descent_apply, tower, tower]
  exact square_deck m.property x

theorem lower_generator : ∃ v ∈ U, B = zpowers (v ^ 2) := by
  obtain ⟨t, _, hm, ht, _⟩ := witnesses
  let m : M := ⟨t, hm⟩
  have hv : restriction m ∈ U := ⟨m,rfl⟩
  have hne : restriction m ^ 2 ≠ 1 := by
    intro he
    rw [← map_pow, ← MonoidHom.mem_ker, restriction_ker] at he
    have hd := J.orderOf_dvd_natCard (show t ^ 2 ∈ J from he)
    rw [card_J, orderOf_pow, ht] at hd
    contradiction
  refine ⟨restriction m, hv, (eq_of_le_of_card_ge (zpowers_le.mpr (square_lower hv)) ?_).symm⟩
  rw [card_B, Nat.card_zpowers]
  have hp := orderOf_pos (restriction m ^ 2)
  have hn := mt orderOf_eq_one_iff.mp hne
  omega

theorem middle_normalizer_le : normalizer (U : Set Middle) ≤ R := by
  obtain ⟨v, hv, he⟩ := lower_generator
  intro g hg
  apply normalizes_generator he
  rw [map_pow]
  exact square_lower (((mem_normalizer_iff.mp hg) v).mp hv)

theorem card_R : Nat.card R = 2 * Nat.card lowerDescent.range :=
  (DiamondDeck.card_norm _ cover_lower.2).trans
    (congrArg (fun n => n * Nat.card lowerDescent.range) cover_lower.1)

/-- At least eight base automorphisms lift along the lower double cover. -/
theorem eight_dvd_lower : 8 ∣ Nat.card lowerDescent.range := by
  have hd := card_dvd_of_le (le_normalizer.trans middle_normalizer_le)
  rw [card_U, card_R] at hd
  omega

theorem middle_self_normalizing (h : Nat.card lowerDescent.range < 16) :
    normalizer (U : Set Middle) = U := by
  apply Eq.symm
  apply eq_of_le_of_card_ge le_normalizer
  have hl := card_le_of_le middle_normalizer_le
  have hd := eight_dvd_lower
  rw [card_R] at hl
  rw [card_U]
  omega

theorem middle_orders (h : Nat.card lowerDescent.range < 16) :
    Nat.card Middle ∈ ({16, 48} : Finset ℕ) :=
  Central80.two_orders genus_middle_field U card_U (middle_self_normalizing h)

/-- A bound on the lower image leaves just one possible larger group.
In that case all 48 automorphisms of the middle curve would lift. -/
theorem upper_alternatives (h : Nat.card lowerDescent.range < 16) :
    C = ⊤ ∧ (Nat.card G = 32 ∨
      (Nat.card G = 96 ∧ Nat.card Middle = 48 ∧ descend.range = ⊤)) := by
  have hm := middle_orders h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hd : Nat.card descend.range ∣ Nat.card Middle := descend.range.card_subgroup_dvd_card
  have hl : Nat.card U ∣ Nat.card descend.range := card_dvd_of_le U_le_range
  rw [card_U] at hl
  have hi : Nat.card descend.range = 16 ∨ Nat.card descend.range = 48 := by
    have hu := Nat.le_of_dvd (by omega : 0 < Nat.card Middle) hd
    have hp := Nat.card_pos (α := descend.range)
    have h32 : Nat.card descend.range ≠ 32 := by
      intro he
      rw [he] at hd
      omega
    omega
  have hc : Nat.card C = 2 * Nat.card descend.range := card_centralizer
  have ht : C = ⊤ := by
    rcases descent_or_large_normalizer with he | he
    · exact he
    have := he.trans (card_dvd_of_le N_le_C)
    omega
  refine ⟨ht, ?_⟩
  rw [ht, card_top] at hc
  change Nat.card G = 2 * Nat.card descend.range at hc
  rcases hi with h16 | h48
  · exact .inl (by omega)
  have hu := Nat.le_of_dvd (by omega : 0 < Nat.card Middle) hd
  have he : Nat.card Middle = 48 := by omega
  exact .inr ⟨by omega, he, eq_of_le_of_card_ge le_top (by rw [card_top, he, h48])⟩

theorem upper_orders_of_base (h : Nat.card Lower = 8) :
    Nat.card G = 32 ∨ Nat.card G = 96 := by
  have : Finite Lower := Nat.finite_of_card_ne_zero (by omega)
  have hb : Nat.card lowerDescent.range ≤ Nat.card Lower := lowerDescent.range.card_le_card_group
  exact (upper_alternatives (by omega)).2.imp_right And.left

end
end Paper60.SectionEight.Thirty
