import Paper60.Row30.Canonical
import Paper60.Row40.Complete
import Paper60.Row40.Disc
import Paper60.Row40.Faithful
import Paper60.Row40.NetBound
import Paper60.Row40.Sections
import Paper60.Row40.Transport

/-! # The full analytic automorphism group at level 40, Table 1, row 17

The five weight-two sections act as projective coordinates on the curve.
Their three quadratic relations allow at most two projectivities on the net
and a kernel of order at most sixteen. The thirty-two modular automorphisms realize
the resulting upper bound.
-/

namespace Paper60.Row40
open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

open NearHurwitzWork.L40b (k40b_genus)

/-- Five independent weight-two cusp forms. -/
theorem etaCuspForm_independent : LinearIndependent ℂ etaCuspForm :=
  LinearIndependent.of_comp ratioLinear r_independent

theorem r_mem (i : Fin 5) : r i ∈ riemannRochSpace poles := ratio_mem (etaCuspForm i)

/-- The five functions generate the meromorphic function field. -/
theorem r_generate : IntermediateField.adjoin ℂ (Set.range r) = ⊤ :=
  eq_top_of_products r r_mem products_r_independent _
    (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

/-- The upper bound on the function-field automorphism group of the intermediate curve. -/
theorem field_bound : Nat.card (L40 ≃ₐ[ℂ] L40) ≤ 32 := by
  choose A k ha hk hact using Row30.canonical_action MeromorphicFunction.isFunctionField
    k40b_genus poles poles_degree r r_mem r_independent
  apply card_le_thirty_two discLabel discLabel_eq A ha
    (faithful r r_mem r_normalized products_r_independent A k hk hact)
  intro σ
  exact net_transport r (quad_net r r_quadrics)
    (quad_complete r r_quadrics products_r_independent) σ (A σ) (ha σ) (k σ) (hact σ)

theorem modular_card : Nat.card {u : Aut (gammaDelta 40 D) // IsModular u} = 32 :=
  NearHurwitzWork.L40b.modular_card

/-- Exact order on the compact analytic curve in Table 1, zero-based row 17. -/
theorem card_middle : Nat.card (Aut (gammaDelta 40 D)) = 32 := by
  apply le_antisymm
  · rw [NearHurwitzWork.L40b.card_aut_eq_card_fieldAut]
    exact field_bound
  · rw [← modular_card]
    exact Finite.card_subtype_le _

theorem middle_classification :
    Nat.card (Aut (gammaDelta 40 D)) = 32 ∧
      ∀ u : Aut (gammaDelta 40 D), IsModular u := by
  refine ⟨card_middle, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {v : Aut (gammaDelta 40 D) // IsModular v} <
      Nat.card (Aut (gammaDelta 40 D)) := Finite.card_subtype_lt hu
  rw [modular_card, card_middle] at hlt
  exact lt_irrefl _ hlt

end
end Paper60.Row40

namespace Paper60
open Paper60.Analytic

/-- Table 1, zero-based row 17. The intermediate level-40 curve of genus
five has exactly thirty-two analytic automorphisms, all modular. -/
theorem table1_row17_genus_full_aut :
    let r := NormalizerLean.Table1.entries (17 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Aut (gammaDelta r.level r.subgroup)) = 32 ∧
      ∀ u : Aut (gammaDelta r.level r.subgroup), IsModular u :=
  ⟨NearHurwitzWork.L40b.genus_H, Row40.middle_classification⟩

end Paper60
