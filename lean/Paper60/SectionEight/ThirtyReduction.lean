import Paper60.SectionEight.ThirtyBounds
import Paper60.SectionEight.ThirtyParity
import Paper60.SectionEight.ThirtyCosets

/-! # Reduction of the X₁(30) classification to the upper double cover

If the upper deck involution has centralizer of order 32, the only possible
extra indices are 5 and 9. In either case the action on modular cosets is
even. The cyclic order-eight subgroup then puts its square into the normal
core, forcing the deck involution to be central.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti Paper60.Analytic ThirtyCovers
open NormalizerLean (pmOne)

noncomputable section
attribute [local instance] finite_aut finite_field_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- At index five the upper deck involution is central. -/
theorem central_of_index_five (hi : M.index = 5) : C = ⊤ := by
  obtain ⟨t, _, _, ht, _, hj, _⟩ := witnesses
  have hc : Nat.card G = 160 := by rw [← M.index_mul_card, hi, card_M]
  have hs := ThirtyCosets.powers_in_core M t ht
    (fun f => ThirtyParity.sign_trivial genus_field (.inl hc) f t)
  exact central_of_square_in_core ht hj (hs.1 hi)

/-- At index nine the conjugacy class of the upper deck involution
cannot have nine elements. -/
theorem smaller_class_of_index_nine (hi : M.index = 9) : C.index ≠ 9 := by
  intro hi'
  obtain ⟨t, _, hm, ht, _, hj, _⟩ := witnesses
  have hc : Nat.card G = 288 := by rw [← M.index_mul_card, hi, card_M]
  have hs := ThirtyCosets.powers_in_core M t ht
    (fun f => ThirtyParity.sign_trivial genus_field (.inr hc) f t)
  have hz : t ^ 4 ≠ 1 := by rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ht]; decide
  have hcen := centralizer_eq (show t ^ 4 ∈ J by rw [hj]; exact mem_zpowers _) hz
  have hd := ThirtyCosets.square_in_core M card_M (hs.2 hi) (by rw [hcen, hi']) hm
  rw [central_of_square_in_core ht hj hd, index_top] at hi'
  contradiction

theorem card_of_centralizer (h : Nat.card C = 32) : Nat.card G = 32 := by
  have hi := M.index_mul_card
  have hc := C.index_mul_card
  rw [card_M] at hi
  rw [h] at hc
  change C.index * 32 = Nat.card G at hc
  have hp := orders_of_card_C h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with he | he | he
  · exact he
  · rw [central_of_index_five (by omega), card_top] at h
    exact h
  · exact (smaller_class_of_index_nine (by omega) (by omega)).elim

/-- Exact remaining condition on the genus-five curve. The image consists
of those automorphisms that lift along the upper double cover. -/
theorem classification_iff :
    (Nat.card (Aut (gammaDelta 30 (pmOne 30))) = 32 ∧
      ∀ u : Aut (gammaDelta 30 (pmOne 30)), IsModular u) ↔ Nat.card descend.range = 16 := by
  constructor
  · rintro ⟨h, _⟩
    change Nat.card G = 32 at h
    have hu := C.card_le_card_group
    change Nat.card C ≤ Nat.card G at hu
    rw [h] at hu
    have hl := card_le_of_le M_le_C
    rw [card_M] at hl
    change 32 ≤ Nat.card C at hl
    have he := card_centralizer
    omega
  · intro h
    have he := card_of_centralizer (by rw [card_centralizer, h])
    exact ⟨he, classification_of_card he⟩

/-- The full analytic order asserted in Table 1, zero-based row 8,
would suffice for the level-30 case of Corollary 1.2. -/
theorem classification_of_row_eight (hm : Nat.card (Aut (gammaDelta 30 D)) = 16) :
    Nat.card (Aut (gammaDelta 30 (pmOne 30))) = 32 ∧
      ∀ u : Aut (gammaDelta 30 (pmOne 30)), IsModular u := by
  have h := card_of_centralizer (card_C_of_middle hm)
  exact ⟨h, classification_of_card h⟩

end
end Paper60.SectionEight.Thirty
