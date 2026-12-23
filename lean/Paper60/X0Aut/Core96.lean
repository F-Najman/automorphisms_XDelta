import Paper60.X0Aut.Cusps96
import Paper60.SectionEight.DiamondStabilizer
import Paper60.SectionEight.ThirtyFour
import Mathlib.GroupTheory.Nilpotent

/-! # The common normal subgroup in the two remaining overgroup cases

A group of order 20 or 40 has a normal Sylow five-subgroup and hence
a quotient of order four. The signature (2,4,5) forbids this quotient.
The coset actions in degrees three and five therefore both have kernel
of order 32. -/
namespace Paper60.X0Aut.L96
open Subgroup

private theorem index_four {G : Type*} [Group G] [Finite G]
    (hc : Nat.card G = 20 ∨ Nat.card G = 40) :
    ∃ U : Subgroup G, U.index = 4 ∧ U.Normal := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 G := Classical.arbitrary _
  have hp : Nat.card P = 5 := by
    rw [P.card_eq_multiplicity]
    rcases hc with h|h <;> rw [h] <;> decide +kernel
  have hi := P.toSubgroup.index_mul_card
  change _ * Nat.card P = _ at hi
  rw [hp] at hi
  have hs : Nat.card (Sylow 5 G) = 1 := by
    have hm : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
    have hd := P.card_dvd_index
    have h8 : P.toSubgroup.index ∣ 8 := by
      rcases (show P.toSubgroup.index = 4 ∨ P.toSubgroup.index = 8 by omega) with h|h <;>
        rw [h]; decide
    have h := hd.trans h8
    have hle := Nat.le_of_dvd (by decide : 0 < 8) h
    interval_cases Nat.card (Sylow 5 G) <;> first | rfl | contradiction
  let : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp hs).1
  let : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hq : Nat.card (G ⧸ P.toSubgroup) = 4 ∨ Nat.card (G ⧸ P.toSubgroup) = 8 := by
    rw [← index_eq_card]; omega
  have h2 : IsPGroup 2 (G ⧸ P.toSubgroup) := by
    rcases hq with h|h
    · exact IsPGroup.of_card (n := 2) h
    · exact IsPGroup.of_card (n := 3) h
  let : Group.IsNilpotent (G ⧸ P.toSubgroup) := h2.isNilpotent
  obtain ⟨U,hU,hN⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    (show 4 ∣ Nat.card (G ⧸ P.toSubgroup) by omega)
  exact ⟨U.comap (QuotientGroup.mk' _),
    (U.index_comap_of_surjective (QuotientGroup.mk'_surjective _)).trans hU, inferInstance⟩

noncomputable section
local instance : Finite (Analytic.Aut H) := OpusBases.X96T.finiteAut
local instance : CompactSpace X := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : Finite (K ≃ₐ[ℂ] K) := OpusBases.X96T.finiteFieldAut

theorem core_card (h : Nat.card (Analytic.Aut H) ≠ 64) : Nat.card M.normalCore = 32 := by
  have hc := refined_orders
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have hi := M.index_mul_card
  rw [show Nat.card M = 64 from modular_card] at hi
  have hn : M.normalCore.index ≠ M.index := by
    intro he
    have eq := eq_of_index_dvd_index M.normalCore_le he.dvd
    have htop : M.Normal := eq ▸ M.normalCore_normal
    have : M = ⊤ := self_normalizing.symm.trans (normalizer_eq_top_iff.mpr htop)
    rw [this, index_top] at hi
    omega
  have hd := index_dvd_of_le M.normalCore_le
  have hf := M.index_normalCore_dvd_factorial_index
  have hm := M.normalCore.index_mul_card
  rcases hc.resolve_left h with hG|hG
  · have h3 : M.index = 3 := by omega
    rw [h3] at hd hf hn
    change M.normalCore.index ∣ 6 at hf
    have := Nat.le_of_dvd (by decide : 0 < 6) hf
    have := M.normalCore.index_pos
    have he : M.normalCore.index = 6 := by omega
    rw [he] at hm
    omega
  have h5 : M.index = 5 := by omega
  rw [h5] at hd hf hn
  change M.normalCore.index ∣ 120 at hf
  have h40 := Nat.dvd_gcd hf (M.normalCore.index_dvd_card.trans hG.dvd)
  change M.normalCore.index ∣ 40 at h40
  have test : ∀ i < 41, 5 ∣ i → i ∣ 40 → i ≠ 5 → i = 10 ∨ i = 20 ∨ i = 40 := by decide
  rcases test _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h40)) hd h40 hn with he|he
  · rw [he] at hm; omega
  rw [index_eq_card] at he
  obtain ⟨U,hU,hN⟩ := index_four he
  let L := U.comap (QuotientGroup.mk' M.normalCore)
  have hL : L.index = 4 := (U.index_comap_of_surjective (QuotientGroup.mk'_surjective _)).trans hU
  let e := PlaceStab.autField (X := X)
  let : (L.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
  exact (SectionEight.ThirtyFour.no_index_four_320 (X := X) k_genus hG
    (L.map e.toMonoidHom) ((index_map_equiv (H := L) e).trans hL)).elim

open OpusBases.X96T (tAut x0 tAut_x0 tAut_isModular orderOf_tAut)

theorem core_index (h : Nat.card (Analytic.Aut H) ≠ 64) :
    (M.normalCore.subgroupOf M).index = 2 := by
  have he := M.normalCore.relIndex_mul_card M
  rw [inf_eq_left.mpr M.normalCore_le, core_card h, show Nat.card M = 64 from modular_card] at he
  change M.normalCore.relIndex M = 2
  omega

theorem translation_not_in_core (h : Nat.card (Analytic.Aut H) ≠ 64) :
    tAut ∉ M.normalCore := by
  intro ht
  have maps (a : Analytic.Aut H) (x : X) (hx : x ∈ cusps) : a x ∈ cusps := by
    obtain ⟨b,_,rfl⟩ := cusp_orbit x hx
    apply (cusp_iff_fixed_four _).mpr
    exact ⟨_, M.normalCore_le (Normal.conj_mem _ ht (a*b)),
      ((MulAut.conj (a*b)).orderOf_eq _).trans orderOf_tAut, conj_fix (a*b) _ tAut_x0⟩
  have all (a : Analytic.Aut H) : a ∈ M :=
    modular_of_cusp_invariance (fun x => maps a x) (fun x => maps a⁻¹ x)
  have he : M = ⊤ := top_unique fun a _ => all a
  have hc : Nat.card M = 64 := modular_card
  rw [he, card_top] at hc
  exact h hc

/-- An automorphism fixing infinity is modular, even if the full group is larger. -/
theorem fix_infinity (a : Analytic.Aut H) (ha : a x0 = x0) : a ∈ M := by
  by_cases h : Nat.card (Analytic.Aut H) = 64
  · exact all_modular_iff.mpr (by omega) a
  let : MulAction (Analytic.Aut H) X := {
    smul := fun u x => u x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let S := MulAction.stabilizer (Analytic.Aut H) x0
  let : IsCyclic S := SectionEight.DiamondStabilizer.cyclic_of_fixed S x0 fun _ hg => hg
  have hc : a * tAut = tAut * a :=
    congrArg S.subtype ((show IsMulCommutative S from inferInstance).is_comm.comm (⟨a,ha⟩ : S) (⟨tAut,tAut_x0⟩ : S))
  rw [← self_normalizing]
  apply mem_normalizer_fintype
  intro b hb
  by_cases hb' : b ∈ M.normalCore
  · exact M.normalCore_le (Normal.conj_mem _ hb' a)
  have ht : tAut * b ∈ M.normalCore :=
    (mul_mem_iff_of_index_two (core_index h) (a := ⟨tAut,tAut_isModular⟩) (b := ⟨b,hb⟩)).mpr
      (iff_of_false (translation_not_in_core h) hb')
  have hm := M.normalCore_le (Normal.conj_mem _ ht a)
  rw [← mul_assoc, hc, mul_assoc, mul_assoc] at hm
  exact (M.mul_mem_cancel_left (show tAut ∈ M from tAut_isModular)).mp hm

/-- On X₀(96) it suffices to send any one cusp to a cusp. -/
theorem modular_of_cusp_image {a : Analytic.Aut H} {x : X} (hx : x ∈ cusps)
    (hy : a x ∈ cusps) : Analytic.IsModular a := by
  obtain ⟨b,hb,rfl⟩ := cusp_orbit x hx
  obtain ⟨c,hc,he⟩ := cusp_orbit _ hy
  have hm := fix_infinity (c⁻¹*a*b) (by
    change c.symm (a (b x0)) = x0
    rw [← he,c.symm_apply_apply])
  exact (M.mul_mem_cancel_left (M.inv_mem hc)).mp ((M.mul_mem_cancel_right hb).mp hm)

end
end Paper60.X0Aut.L96
