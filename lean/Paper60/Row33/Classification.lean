import Paper60.Row30.Canonical
import Paper60.Row33.Complete
import Paper60.Row33.Disc
import Paper60.Row33.Faithful
import Paper60.Row33.NetBound
import Paper60.Row33.Sections
import Paper60.Row33.Transport
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # The full analytic automorphism group at level 33, Table 1, row 11

The five weight-two sections act as projective coordinates on the curve.
Their three quadratic relations allow at most two projectivities on the net
and a kernel of order at most four. The eight modular automorphisms realize
the resulting upper bound.
-/

namespace Paper60.Row33
open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  (gammaDelta 33 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
attribute [local instance] finite_middle_field

/-- Cancelling the common eta factor gives five independent weight-two cusp forms. -/
theorem etaCuspForm_independent : LinearIndependent ℂ (etaCuspForm etaForm_quadrics) :=
  LinearIndependent.of_comp ratioLinear r_independent

theorem r_mem (i : Fin 5) : r i ∈ riemannRochSpace poles := ratio_mem (etaCuspForm etaForm_quadrics i)

/-- The five functions generate the meromorphic function field. -/
theorem r_generate : IntermediateField.adjoin ℂ (Set.range r) = ⊤ :=
  eq_top_of_products r r_mem products_r_independent _
    (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

/-- The upper bound on the function-field automorphism group of the intermediate curve. -/
theorem field_bound : Nat.card (L33 ≃ₐ[ℂ] L33) ≤ 8 := by
  choose A k ha hk hact using Row30.canonical_action MeromorphicFunction.isFunctionField
    genus_middle_field poles poles_degree r r_mem r_independent
  apply card_le_eight discLabel discLabel_eq A ha
    (faithful r r_mem r_normalized products_r_independent A k hk hact)
  intro σ
  exact net_transport r (quad_net r r_quadrics)
    (quad_complete r r_quadrics products_r_independent) σ (A σ) (ha σ) (k σ) (hact σ)

theorem finite_middle : Finite (Aut (gammaDelta 33 D)) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_middle

theorem modular_card : Nat.card {u : Aut (gammaDelta 33 D) // IsModular u} = 8 :=
  table1_modularAutomorphisms 11

/-- Exact order on the compact analytic curve in Table 1, zero-based row 11. -/
theorem card_middle : Nat.card (Aut (gammaDelta 33 D)) = 8 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← modular_card]
    exact Finite.card_subtype_le _

theorem middle_classification :
    Nat.card (Aut (gammaDelta 33 D)) = 8 ∧
      ∀ u : Aut (gammaDelta 33 D), IsModular u := by
  refine ⟨card_middle, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {v : Aut (gammaDelta 33 D) // IsModular v} <
      Nat.card (Aut (gammaDelta 33 D)) := Finite.card_subtype_lt hu
  rw [modular_card, card_middle] at hlt
  exact lt_irrefl _ hlt

end
end Paper60.Row33

namespace Paper60
open Paper60.Analytic

/-- Table 1, zero-based row 11. The intermediate level-33 curve of genus
five has exactly eight analytic automorphisms, all modular. -/
theorem table1_row11_genus_full_aut :
    let r := NormalizerLean.Table1.entries (11 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ u : Aut (gammaDelta r.level r.subgroup), IsModular u :=
  ⟨Row33.genus_middle, Row33.middle_classification⟩

end Paper60
