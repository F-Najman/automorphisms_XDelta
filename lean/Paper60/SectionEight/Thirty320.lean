import Paper60.SectionEight.ThirtyBase
import Paper60.SectionEight.ThirtyFiveAction

/-! # The order-320 case descends through the intermediate curve

An orbit of five upper deck involutions would generate a normal elementary
abelian subgroup. The dihedral subgroup forces its order down to eight,
so conjugation by a five-element must be trivial, a contradiction.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.Analytic ThirtyCovers ThirtyFiveAction

noncomputable section
attribute [local instance] finite_aut finite_middle finite_middle_field finite_lower

local instance : CompactSpace Y :=
  (gammaDelta 30 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- All automorphisms would preserve the upper double cover, even though
the full degree-four cover would have five conjugates. -/
theorem central_of_320 (h : Nat.card G = 320) : C = ⊤ := by
  have hd := index_dvd_of_le N_le_C
  rw [(normalizer_of_320 h).2.2] at hd
  rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hd with h1 | h5
  · exact index_eq_one.mp h1
  have hc : Nat.card C = 64 := by
    have := C.index_mul_card
    rw [h5, h] at this
    omega
  obtain ⟨t, w, hm, ht, _, hj, _, hw, _, _, hinv⟩ := witnesses
  let z := t ^ 4
  have hz : orderOf z = 2 := by unfold z; rw [orderOf_pow, ht]; decide
  have he : centralizer {z} = C := centralizer_eq
    (by rw [hj]; exact mem_zpowers _) (fun e => by rw [e, orderOf_one] at hz; contradiction)
  have hzcore : z ∈ C.normalCore := fourth_in_core C h5 t ht
  let E := normalClosure {z}
  have hze : z ∈ E := subset_normalClosure (Set.mem_singleton _)
  have hle : E ≤ C := (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr hzcore)).trans C.normalCore_le
  have hsq : ∀ a ∈ E, a ^ 2 = 1 := fun _ ha =>
    square_one (orderOf_dvd_iff_pow_eq_one.mp hz.dvd) (by rw [he]; exact hzcore) ha
  have hu := dihedral_bound C E hle hsq (M_le_C hm) (M_le_C hw) hze ht hinv hc
  have hlo : 5 ≤ Nat.card E := by
    have hsub : conjugatesOf z ⊆ (E : Set G) := by
      intro a ha
      obtain ⟨g, rfl⟩ := isConj_iff.mp ha
      exact Normal.conj_mem _ hze g
    change 5 ≤ Nat.card (E : Set G)
    rw [← h5, ← he, index_centralizer_eq_ncard, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub
  have hdiv := card_dvd_of_le hle
  rw [hc] at hdiv
  have h8 : Nat.card E = 8 := by interval_cases Nat.card E <;> first | rfl | contradiction
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [h]; decide)
  have hgC : g ∈ C := he ▸ mem_centralizer_singleton_iff.mpr (centralizes_eight E h8 g hg z hze)
  have hv := C.orderOf_dvd_natCard hgC
  rw [hg, hc] at hv
  contradiction

/-- The order-320 candidate requires the full group of the intermediate
genus-five curve to have order 160, with every automorphism lifting. -/
theorem middle_of_320 (h : Nat.card G = 320) :
    Nat.card Middle = 160 ∧ descend.range = ⊤ := by
  have hc := card_centralizer
  rw [central_of_320 h, card_top, h] at hc
  have hr : Nat.card descend.range = 160 := by omega
  have hd : 160 ∣ Nat.card Middle := hr ▸ descend.range.card_subgroup_dvd_card
  have he : Nat.card Middle =
      Nat.card (MeromorphicFunction Y ≃ₐ[ℂ] MeromorphicFunction Y) :=
    Nat.card_congr (PlaceStab.autField (X := Y)).toEquiv
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := MeromorphicFunction Y)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [genus_middle_field]; decide)
  rw [← he, genus_middle_field] at hgap
  have hp := Nat.card_pos (α := Middle)
  have hm : Nat.card Middle = 160 := by omega
  exact ⟨hm, eq_of_le_of_card_ge le_top (by rw [card_top, hm, hr])⟩

theorem lower_of_320 (h : Nat.card G = 320) :
    Nat.card R = 32 ∧ fullDescent.range = lowerDescent.range := by
  have hf := (normalizer_of_320 h).2.1
  have hd := card_dvd_of_le full_le_lower
  rw [hf] at hd
  have hm : Nat.card R ∣ Nat.card Middle := R.card_subgroup_dvd_card
  rw [card_R, (middle_of_320 h).1] at hm
  have hn : ¬ 5 ∣ Nat.card lowerDescent.range :=
    fun hv => five_not_dvd_base (hv.trans lowerDescent.range.card_subgroup_dvd_card)
  have hu := Nat.le_of_dvd (by decide : 0 < 160) hm
  have check : ∀ n < 81, 16 ∣ n → 2 * n ∣ 160 → ¬ 5 ∣ n → n = 16 := by decide +kernel
  have hl := check _ (by omega) hd hm hn
  exact ⟨by rw [card_R, hl], eq_of_le_of_card_ge full_le_lower (by rw [hf, hl])⟩

end
end Paper60.SectionEight.Thirty
