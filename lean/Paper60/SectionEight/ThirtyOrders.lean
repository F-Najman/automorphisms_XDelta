import Paper60.SectionEight.ThirtyBranch
import Paper60.SectionEight.ThirtyMiddle

/-! # Excluding orders 160 and 288 on X₁(30)

At either order, odd index makes the upper deck involution central and
transfer forces the modular subgroup to be normal. Then the four diamonds
are normal too. Fricke exchanges their two generators, giving a subgroup
of index two, contrary to the branch signatures.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti Paper60.Analytic ThirtyCovers

noncomputable section
attribute [local instance] finite_aut finite_field_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The centralizer of a generator of a normal diamond group has index two. -/
theorem index_two_of_diamond_normal (hn : N = ⊤) : ∃ L : Subgroup G, L.index = 2 := by
  obtain ⟨t, w, hm, ht, hk, _, _, _, _, _, hw⟩ := witnesses
  have hd : orderOf (t ^ 2) = 4 := by rw [orderOf_pow, ht]; decide
  have hK : K.Normal := normalizer_eq_top_iff.mp hn
  have hsub : conjugatesOf (t ^ 2) ⊆ (K : Set G) \ (J : Set G) := by
    intro x hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hx
    refine ⟨hK.conj_mem _ (square_deck hm) g, fun h => ?_⟩
    have hh := J.orderOf_dvd_natCard h
    have he := ((MulAut.conj g).orderOf_eq (t ^ 2)).trans hd
    change orderOf (g * t ^ 2 * g⁻¹) = 4 at he
    rw [he, card_J] at hh
    contradiction
  let L := centralizer {t ^ 2}
  have hu : L.index ≤ 2 := by
    have he := Set.ncard_sdiff_add_ncard_of_subset (show (J : Set G) ⊆ K from J_le_K)
    rw [← Nat.card_coe_set_eq (s := (J : Set G)), ← Nat.card_coe_set_eq (s := (K : Set G))] at he
    change _ + Nat.card J = Nat.card K at he
    rw [card_J, card_K] at he
    unfold L
    rw [index_centralizer_eq_ncard]
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  refine ⟨L, ?_⟩
  have hp := L.index_pos
  suffices L.index ≠ 1 by omega
  intro hi
  have hcomm := (mem_centralizer_singleton_iff.mp
    (show w ∈ L by rw [index_eq_one.mp hi]; trivial)).eq
  have he : MulAut.conj w (t ^ 2) = t ^ 2 := by
    change w * t ^ 2 * w⁻¹ = t ^ 2
    rw [hcomm, mul_inv_cancel_right]
  rw [map_pow, show MulAut.conj w t = t⁻¹ from hw, inv_pow] at he
  have hh : orderOf (t ^ 2) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [sq]; exact (congrArg (fun x => x * t ^ 2) he.symm).trans (inv_mul_cancel _))
  rw [hd] at hh
  contradiction

set_option maxHeartbeats 900000 in
theorem exclude_odd_orders (h : Nat.card G = 160 ∨ Nat.card G = 288) : False := by
  have hi := M.index_mul_card
  rw [card_M] at hi
  have hc := central_of_odd_index (by rw [Nat.odd_iff]; omega)
  obtain ⟨t, _, _, ht, _, hj, _⟩ := witnesses
  have hz : orderOf (t ^ 4) = 2 := by rw [orderOf_pow, ht]; decide
  have he := (centralizer_eq (show t ^ 4 ∈ J by rw [hj]; exact mem_zpowers _)
    (fun h => by rw [h, orderOf_one] at hz; contradiction)).trans hc
  have hn := ThirtyBranch.normal (X := X) genus_field M card_M (t ^ 4) hz (fun a =>
    (mem_centralizer_singleton_iff.mp (show a ∈ centralizer {t ^ 4} by rw [he]; trivial)).symm) h
  obtain ⟨L, hL⟩ := index_two_of_diamond_normal
    (top_unique ((normalizer_eq_top_iff.mpr hn).symm.le.trans normalizer_le))
  exact ThirtyParity.no_index_two (X := X) genus_field h (L.map (PlaceStab.autField (X := X)).toMonoidHom)
    (((Subgroup.index_map_equiv (H := L) (PlaceStab.autField (X := X)))).trans hL)

/-- The seven remaining unconditional candidates for the full analytic group. -/
theorem remaining_orders :
    Nat.card G ∈ ({32,64,96,128,192,320,384} : Finset ℕ) := by
  have hp := possible_orders
  have hn : ¬ (Nat.card G = 160 ∨ Nat.card G = 288) := exclude_odd_orders
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  omega

theorem odd_orders (h : Odd M.index) : Nat.card G = 32 ∨ Nat.card G = 96 := by
  have hp := remaining_orders
  have hi := M.index_mul_card
  rw [card_M] at hi
  rw [Nat.odd_iff] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  omega

end
end Paper60.SectionEight.Thirty
