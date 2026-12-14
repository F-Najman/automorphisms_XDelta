import Paper60.SectionEight.ThirtyTower
import Mathlib.GroupTheory.Sylow

/-! # The deck involution and the modular subgroup of X₁(30)

An element normalizing the modular group must normalize its group of
squares. The same argument for the cyclic diamonds shows that it fixes the
unique nontrivial deck transformation of the upper double cover.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic ClaudeWork.DescentModular ThirtyCovers
open NormalizerLean (pmOne)

noncomputable section
attribute [local instance] finite_aut

private theorem normalizes_generator {A : Type*} [Group A] [Finite A]
    {L : Subgroup A} {d g : A} (h : L = zpowers d) (hd : MulAut.conj g d ∈ L) :
    g ∈ normalizer (L : Set A) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  apply eq_of_le_of_card_ge
  · rw [h, MonoidHom.map_zpowers]
    exact zpowers_le.mpr (h ▸ hd)
  · rw [card_map_of_injective (MulAut.conj g).injective]

theorem normalizer_le : normalizer (M : Set G) ≤ N := by
  obtain ⟨t, _, ht, _, hk, _⟩ := witnesses
  intro g hg
  apply normalizes_generator hk
  rw [map_pow]
  exact square_deck (((mem_normalizer_iff.mp hg) t).mp ht)

theorem N_le_C : N ≤ C := by
  obtain ⟨t, _, ht, _, _, hj, _⟩ := witnesses
  intro g hg
  apply normalizes_generator hj
  rw [show 4 = 2 * 2 by decide, pow_mul, map_pow]
  exact square_upper (((mem_normalizer_iff.mp hg) _).mp (square_deck ht))

theorem M_le_C : M ≤ C := M_le_N.trans N_le_C

theorem centralizer_eq {z : G} (hz : z ∈ J) (hne : z ≠ 1) :
    centralizer {z} = C := by
  have uniq {d : G} (hd : d ∈ J) (hn : d ≠ 1) : d = z := by
    have hu := (Nat.card_eq_two_iff' (1 : J)).mp card_J
    exact congrArg Subtype.val (hu.unique (y₁ := ⟨d,hd⟩) (y₂ := ⟨z,hz⟩)
      (fun he => hn (congrArg Subtype.val he)) (fun he => hne (congrArg Subtype.val he)))
  apply le_antisymm
  · intro g hg
    apply centralizer_le_normalizer (J : Set G)
    intro d hd
    by_cases h : d = 1
    · simp [h]
    rw [uniq hd h]
    exact (mem_centralizer_singleton_iff.mp hg).eq.symm
  · intro g hg
    apply mem_centralizer_singleton_iff.mpr
    apply mul_inv_eq_iff_eq_mul.mp
    apply uniq (((mem_normalizer_iff.mp hg) z).mp hz)
    intro he
    apply hne
    exact (MulAut.conj g).injective (he.trans (map_one _).symm)

private theorem sq_core {A : Type*} [Group A] [Finite A] (L : Subgroup A)
    (hi : L.index ≤ 3) {t : A} (ht : t ∈ L) : t ^ 2 ∈ L.normalCore := by
  have hi' : L.normalCore.index ≤ 2 * L.index := by
    have hb := L.index_normalCore_le_factorial_index
    have hp := L.index_pos
    interval_cases h : L.index <;> simp [Nat.factorial] at hb ⊢ <;> omega
  let S := L.normalCore.subgroupOf L
  have hi'' : S.index ≤ 2 := by
    have hm := relIndex_mul_index L.normalCore_le
    exact Nat.le_of_mul_le_mul_right (hm.trans_le hi') L.index_pos
  have hp := S.index_pos
  change (⟨t, ht⟩ : L) ^ 2 ∈ S
  rcases (show S.index = 1 ∨ S.index = 2 by omega) with h | h
  · rw [index_eq_one.mp h]
    trivial
  · exact sq_mem_of_index_two h _

theorem mem_upper {u : G} (hu : u ∈ K) (h2 : u ^ 2 = 1) : u ∈ J := by
  obtain ⟨t, _, _, ht, hk, _, _⟩ := witnesses
  have hc : IsCyclic K := by rw [hk]; infer_instance
  let d : K := ⟨u,hu⟩
  have hd : d ^ 2 = 1 := Subtype.ext h2
  have hle : zpowers d ≤ J.subgroupOf K := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers,
      Nat.card_congr (subgroupOfEquivOfLe J_le_K).toEquiv, card_J]
    exact orderOf_dvd_of_pow_eq_one hd
  exact hle (mem_zpowers d)

theorem central_of_square_in_core {t : G} (ht : orderOf t = 8)
    (hj : J = zpowers (t ^ 4)) (hd : t ^ 2 ∈ M.normalCore) : C = ⊤ := by
  apply top_unique
  intro g _
  apply normalizes_generator hj
  apply mem_upper
  · rw [show 4 = 2 * 2 by decide, pow_mul, map_pow]
    exact square_deck (M.normalCore_le
      (Subgroup.Normal.conj_mem _ hd g))
  · rw [← map_pow, ← pow_mul, show 4 * 2 = orderOf t from ht.symm, pow_orderOf_eq_one, map_one]

/-- If the modular subgroup has index at most three, every automorphism
descends to the intermediate genus-five curve. -/
theorem central_of_index_le_three (hi : M.index ≤ 3) : C = ⊤ := by
  obtain ⟨t, _, h, ht, _, hj, _⟩ := witnesses
  exact central_of_square_in_core ht hj (sq_core M hi h)

theorem thirty_two_dvd : 32 ∣ Nat.card G :=
  card_M ▸ M.card_subgroup_dvd_card

/-- An extra factor of two in the group order already occurs in the
normalizer of the diamonds. -/
theorem sixty_four_dvd_normalizer (h : 64 ∣ Nat.card G) : 64 ∣ Nat.card N :=
  (Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 5) h card_M).trans
    (card_dvd_of_le normalizer_le)

abbrev descend := DiamondDeck.descent hD cover_upper.2

theorem card_centralizer : Nat.card C = 2 * Nat.card descend.range := by
  exact (DiamondDeck.card_norm hD cover_upper.2).trans
    (congrArg (fun n => n * Nat.card descend.range) cover_upper.1)

theorem classification_of_card (h : Nat.card G = 32) : ∀ u : G, IsModular u := by
  have he : M = ⊤ := eq_of_le_of_card_ge le_top (by rw [card_top, card_M, h])
  exact fun u => (mem_modular u).mp (he.symm ▸ mem_top u)

theorem card_C_of_middle (hm : Nat.card (Aut (gammaDelta 30 D)) = 16) :
    Nat.card C = 32 := by
  have : Finite (Aut (gammaDelta 30 D)) := Nat.finite_of_card_ne_zero (by omega)
  have hl := card_le_of_le M_le_C
  have hu := descend.range.card_le_card_group
  rw [card_M] at hl
  rw [card_centralizer] at hl ⊢
  omega

end
end Paper60.SectionEight.Thirty
