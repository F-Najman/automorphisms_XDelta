import Paper60.SectionEight.ThirtyOrders

/-! # Comparing the two descent images on X₀(30)

An automorphism lifting all the way to X₁(30) also lifts to the
genus-five intermediate curve. Divisibility by 16 in the first image
detects exactly the even modular indices upstairs.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti Paper60.Analytic ClaudeWork.DescentModular ThirtyCovers
open NormalizerLean (pmOne)

noncomputable section
attribute [local instance] finite_aut finite_middle

abbrev fullDescent := DiamondDeck.descent (le_top : pmOne 30 ≤ ⊤) DiamondCovers.cover_30.2

theorem full_le_lower : fullDescent.range ≤ lowerDescent.range := by
  rintro _ ⟨u, rfl⟩
  let v := descend (inclusion N_le_C u)
  have he (y : Y) : forget (le_top : D ≤ ⊤) (v y) =
      fullDescent u (forget (le_top : D ≤ ⊤) y) := by
    obtain ⟨x, rfl⟩ := forget_surjective hD y
    unfold v
    rw [← DiamondDeck.descent_apply, tower, tower]
    exact DiamondDeck.descent_apply _ DiamondCovers.cover_30.2 u x
  let a : R := ⟨v, DiamondDeck.mem_norm_of_descends _ v (fullDescent u) he⟩
  refine ⟨a, Diffeomorph.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := forget_surjective (le_top : D ≤ ⊤) y
  exact (DiamondDeck.descent_apply _ cover_lower.2 a x).symm.trans (he x)

theorem card_N : Nat.card N = 4 * Nat.card fullDescent.range :=
  (DiamondDeck.card_norm _ DiamondCovers.cover_30.2).trans
    (congrArg (fun n => n * Nat.card fullDescent.range) DiamondCovers.cover_30.1)

theorem even_iff_full : Even M.index ↔ 16 ∣ Nat.card fullDescent.range := by
  have hi := M.index_mul_card
  rw [card_M] at hi
  rw [Nat.even_iff]
  constructor
  · intro he
    have hd := sixty_four_dvd_normalizer (by omega)
    rw [card_N] at hd
    omega
  · intro hd
    have hn : 64 ∣ Nat.card N := by rw [card_N]; omega
    have hu : 64 ∣ Nat.card G := hn.trans N.card_subgroup_dvd_card
    rw [← hi] at hu
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mul_dvd_mul_right
      (by decide : 0 < 32) (show 2 * 32 ∣ M.index * 32 from hu))

/-- At odd modular index the larger order forces exactly 48 liftable
automorphisms of the genus-five curve. -/
theorem alternatives_of_full (h : ¬ 16 ∣ Nat.card fullDescent.range) :
    C = ⊤ ∧ (Nat.card G = 32 ∨ (Nat.card G = 96 ∧ Nat.card descend.range = 48)) := by
  have ho : Odd M.index := Nat.not_even_iff_odd.mp (mt even_iff_full.mp h)
  have ht := central_of_odd_index ho
  refine ⟨ht, (odd_orders ho).imp_right fun he => ⟨he, ?_⟩⟩
  have hc := card_centralizer
  rw [ht, card_top] at hc
  change Nat.card G = 2 * Nat.card descend.range at hc
  omega

theorem orders_of_lower (h : ¬ 16 ∣ Nat.card lowerDescent.range) :
    Nat.card G = 32 ∨ Nat.card G = 96 := by
  have : Finite lowerDescent.range := Finite.of_surjective _
    (MonoidHom.rangeRestrict_surjective lowerDescent)
  have hf : ¬ 16 ∣ Nat.card fullDescent.range :=
    fun hd => h (hd.trans (card_dvd_of_le full_le_lower))
  exact (alternatives_of_full hf).2.imp_right And.left

/-- Two separate obstructions suffice. The even-index case is detected
on the base, and the index-three case on the intermediate curve. -/
theorem classification_iff_images :
    (Nat.card (Aut (gammaDelta 30 (pmOne 30))) = 32 ∧
      ∀ u : Aut (gammaDelta 30 (pmOne 30)), IsModular u) ↔
      (¬ 16 ∣ Nat.card fullDescent.range) ∧ Nat.card descend.range ≠ 48 := by
  constructor
  · intro h
    have hc := classification_iff.mp h
    refine ⟨mt even_iff_full.mpr ?_, by rw [hc]; decide⟩
    have hi := M.index_mul_card
    rw [card_M, h.1] at hi
    rw [Nat.even_iff]
    omega
  · rintro ⟨hf, hm⟩
    have he := (alternatives_of_full hf).2.resolve_right (fun h => hm h.2)
    exact ⟨he, classification_of_card he⟩

end
end Paper60.SectionEight.Thirty
