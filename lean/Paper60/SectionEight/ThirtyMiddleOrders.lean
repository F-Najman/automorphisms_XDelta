import Paper60.SectionEight.ThirtySmallNormalizer

/-! # The full order on the genus-five intermediate curve at level 30

The lower deck group is characteristic in the modular group. Thus
normality of the modular group would give a central involution, and
the genus-five exclusions apply without any assumption on X₀(30).
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti TauCeti.RiemannSurface Paper60.Analytic ThirtyCovers

noncomputable section
attribute [local instance] finite_aut finite_middle finite_middle_field

local instance : CompactSpace Y :=
  (gammaDelta 30 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem center_of_normal_middle (hn : U.Normal) :
    ∃ z ∈ center Middle, orderOf z = 2 := by
  obtain ⟨v, _, hB⟩ := lower_generator
  have hz : orderOf (v ^ 2) = 2 := by
    rw [← Nat.card_zpowers, ← hB, card_B]
  refine ⟨v ^ 2, mem_center_iff.mpr ?_, hz⟩
  intro g
  have hg : g ∈ R := middle_normalizer_le (by rw [normalizer_eq_top]; trivial)
  have he : v ^ 2 ∈ B := by rw [hB]; exact mem_zpowers _
  have hne : v ^ 2 ≠ 1 := by intro h; rw [h, orderOf_one] at hz; contradiction
  have hx := ((mem_normalizer_iff.mp hg) _).mp he
  have hne' : g * v ^ 2 * g⁻¹ ≠ 1 := fun h =>
    hne ((MulAut.conj g).injective (h.trans (map_one _).symm))
  apply mul_inv_eq_iff_eq_mul.mp
  have hu := (Nat.card_eq_two_iff' (1 : B)).mp card_B
  exact congrArg Subtype.val (hu.unique (y₁ := ⟨_,hx⟩) (y₂ := ⟨_,he⟩)
    (fun h => hne' (congrArg Subtype.val h)) (fun h => hne (congrArg Subtype.val h)))

/-- Unconditional list for Table 1, zero-based row 8. -/
theorem remaining_middle_orders :
    Nat.card Middle ∈ ({16,32,48,64,96,160,192} : Finset ℕ) :=
  Central80.orders_of_center genus_middle_field U card_U center_of_normal_middle

/-- All possible pairs of orders constrained by descent. An entry
records the order upstairs followed by the order on the middle curve. -/
def compatible (n m : ℕ) : Prop :=
  (n = 32 ∧ m ∈ ({16,32,48,64,96,160,192} : Finset ℕ)) ∨
  (n = 64 ∧ m ∈ ({32,64,96,160,192} : Finset ℕ)) ∨
  (n = 96 ∧ m ∈ ({48,96,192} : Finset ℕ)) ∨
  (n = 128 ∧ m ∈ ({64,192} : Finset ℕ)) ∨
  (n = 192 ∧ m ∈ ({96,192} : Finset ℕ)) ∨
  (n = 320 ∧ m = 160) ∨
  (n = 384 ∧ m ∈ ({64,192} : Finset ℕ))

theorem compatible_orders : compatible (Nat.card G) (Nat.card Middle) := by
  have hm := remaining_middle_orders
  have hg := remaining_orders
  have hd : Nat.card descend.range ∣ Nat.card Middle := descend.range.card_subgroup_dvd_card
  have hc := card_centralizer
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm hg
  unfold compatible
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases descent_alternatives with h | ⟨h,hc',_⟩
  · rw [h, card_top] at hc
    change Nat.card G = 2 * Nat.card descend.range at hc
    rw [show Nat.card descend.range = Nat.card G / 2 by omega] at hd
    rcases hg with h | h | h | h | h | h | h <;> rw [h] at hd ⊢ <;>
      norm_num at hd ⊢ <;> omega
  · rw [hc'] at hc
    rw [show Nat.card descend.range = 64 by omega] at hd
    omega

/-- If the full order upstairs is 384 and descent fails, exactly 64
middle automorphisms lift. Their index is one or three. -/
theorem failure_of_descent (h : C ≠ ⊤) :
    Nat.card G = 384 ∧ Nat.card descend.range = 64 ∧
      (Nat.card Middle = 64 ∨ Nat.card Middle = 192) := by
  obtain ⟨hg,hc,_⟩ := descent_alternatives.resolve_left h
  have hp := compatible_orders
  rw [hg] at hp
  have he := card_centralizer
  rw [hc] at he
  exact ⟨hg, by omega, by simpa [compatible] using hp⟩

end
end Paper60.SectionEight.Thirty
