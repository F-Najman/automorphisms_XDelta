import Paper60.SectionEight.CentralGroup
import Paper60.SectionEight.CentralMatrices
import Paper60.SectionEight.CentralRamification

/-! # Corollary 1.2 on the compact analytic X₁(21)

The modular subgroup has order 24 and centralizes the deck transformation of the
unramified cover of the intermediate curve for {±1, ±8}. By descent it is the full
centralizer. The deck transformation is a square, so the 2-part of the full order
is eight. The Hurwitz gap leaves orders 24, 72, 120 and 168. A modular element of
order six has a fixed point, excluding 120 and 168 and forcing a cyclic stabilizer
of order 18 in the case of 72. The latter is impossible by transfer.
-/

namespace Paper60.SectionEight.Central21

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries Paper60.ClaudeWork.DescentModular
open Paper60.ClaudeWork.CorollaryX1 X1Covers CentralMatrices

noncomputable section

local instance : CompactSpace X :=
  (X1Group 21).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  (X1Group 21).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private abbrev F := MeromorphicFunction X

private theorem genus_field : TauCeti.genus ℂ F = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_x1_21)

local instance : Finite (F ≃ₐ[ℂ] F) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [genus_field]; decide)

local instance : Finite (X1Aut 21) :=
  Finite.of_injective _ (PlaceStab.autField (X := X)).injective

private theorem modular_card : Nat.card {u : X1Aut 21 // IsModular u} = 24 := by
  rw [card_modularAut_X1 21 (by decide) (by decide)]
  decide +kernel

/-- All 24 automorphisms of the compact analytic X₁(21) are modular. -/
theorem card_aut : Nat.card (X1Aut 21) = 24 := by
  have he : Nat.card (X1Aut 21) = Nat.card (F ≃ₐ[ℂ] F) :=
    Nat.card_congr (PlaceStab.autField (X := X)).toEquiv
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := F)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [genus_field]; decide)
  rw [← he, genus_field] at hgap
  obtain ⟨t, ht, -, hm⟩ := square_deck
  have hc : Nat.card (Subgroup.centralizer ({t ^ 2} : Set (X1Aut 21))) = 24 := by
    have hc' : Subgroup.centralizer ({t ^ 2} : Set (X1Aut 21)) =
        modularAutSubgroup (X1Group 21) := by
      ext u
      rw [Subgroup.mem_centralizer_singleton_iff, ← hm]
      rfl
    rw [hc']
    exact modular_card
  have hd := (Subgroup.centralizer ({t ^ 2} : Set (X1Aut 21))).card_subgroup_dvd_card
  rw [hc] at hd
  have h16 := CentralGroup.not_sixteen_dvd ht hc
  obtain ⟨u, hu, x, hx⟩ := exists_order_six_fixed
  have hg : 2 * (TauCeti.genus ℂ F : ℚ) - 2 = 8 := by rw [genus_field]; norm_num
  obtain ⟨h120, h168⟩ := CentralRamification.not_120_or_168 hg u hu x hx
  rw [← he] at h120 h168
  have h72 : Nat.card (X1Aut 21) ≠ 72 := by
    intro h
    obtain ⟨s, hs⟩ := CentralRamification.order_eighteen_of_seventy_two (he.symm.trans h) hg u hu x hx
    exact CentralGroup.no_eighteen ht hc h s hs
  omega

theorem all_modular (u : X1Aut 21) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : X1Aut 21 // IsModular v} < Nat.card (X1Aut 21) :=
    Finite.card_subtype_lt hu
  rw [modular_card, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- The nonidentity deck transformation for {±1, ±8} is central. -/
theorem central_deck :
    ∃ d : X1Aut 21, orderOf d = 2 ∧ (∀ x, d x ≠ x) ∧
      (∀ x, forget pmOne_le_delta21 (d x) = forget pmOne_le_delta21 x) ∧
      d ∈ Subgroup.center (X1Aut 21) := by
  obtain ⟨d, hd, hfree, hover, hm⟩ := X1Descent.deck_involution_21
  exact ⟨d, hd, hfree, hover, Subgroup.mem_center_iff.mpr fun u => ((hm u).mp (all_modular u)).eq⟩

/-- Corollary 1.2 at level 21 on compact complex-analytic modular curves. -/
theorem corollary_1_2_at_21 : Nat.card (X1Aut 21) = 24 ∧ X1AutomorphismConclusion 21 := by
  refine ⟨card_aut, ?_⟩
  exact {
    card_aut := card_aut.trans (by decide +kernel)
    modular_descends := fun u => ⟨all_modular u, exists_modular_descent le_top
      (projective_normalizer_pmOne_le_top 21) u (all_modular u)⟩
    diamonds_normal := x1_diamonds_normal_of_all_modular 21 all_modular
    atkinLehner_exists := exists_x1_atkinLehner_system 21
    generated := x1_generated_of_all_modular 21 (by decide) all_modular }

end

end Paper60.SectionEight.Central21
