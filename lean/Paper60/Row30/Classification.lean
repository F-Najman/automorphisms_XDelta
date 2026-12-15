import Paper60.Row30.Canonical
import Paper60.Row30.Complete
import Paper60.Row30.Disc
import Paper60.Row30.Faithful
import Paper60.Row30.NetBound
import Paper60.Row30.Sections
import Paper60.Row30.Transport

/-! # The automorphism groups of the two curves at level 30

The five weight-two sections have a projectively faithful action on the
canonical net. The discriminant action has at most two projectivities and
its kernel has size at most eight. Restricting modular automorphisms
from the upper curve gives the matching lower bound.
-/

namespace Paper60.Row30
open TauCeti TauCeti.RiemannSurface Paper60.Analytic
open SectionEight.Thirty SectionEight.ThirtyCovers
open NormalizerLean (pmOne)

noncomputable section

local instance : CompactSpace Y :=
  (gammaDelta 30 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
attribute [local instance] finite_middle_field finite_middle

theorem r_mem (i : Fin 5) : r i ∈ riemannRochSpace poles := ratio_mem (coord i)

/-- The five functions generate the meromorphic function field. -/
theorem r_generate : IntermediateField.adjoin ℂ (Set.range r) = ⊤ :=
  eq_top_of_products r r_mem products_r_independent _
    (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

/-- The upper bound on the function-field automorphism group of the intermediate curve. -/
theorem field_bound : Nat.card (L30 ≃ₐ[ℂ] L30) ≤ 16 := by
  choose A k ha hk hact using canonical_action MeromorphicFunction.isFunctionField
    genus_middle_field poles poles_degree r r_mem r_independent
  apply card_le_sixteen discLabel discLabel_eq A ha
    (faithful r r_mem r_normalized products_r_independent A k hk hact)
  intro σ
  exact net_transport r (quad_net r r_quadrics)
    (quad_complete r r_quadrics products_r_independent) σ (A σ) (ha σ) (k σ) (hact σ)

/-- Exact order on the compact analytic curve in Table 1, zero-based row 8. -/
theorem card_middle : Nat.card (Aut (gammaDelta 30 D)) = 16 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← card_U]
    exact U.card_le_card_group

theorem middle_classification :
    Nat.card (Aut (gammaDelta 30 D)) = 16 ∧
      ∀ u : Aut (gammaDelta 30 D), IsModular u := by
  refine ⟨card_middle, fun u => (mem_U u).mp ?_⟩
  have he : U = ⊤ := Subgroup.eq_top_of_card_eq U (card_U.trans card_middle.symm)
  rw [he]
  exact Subgroup.mem_top _

/-- Level 30 of Corollary 1.2 on the compact analytic curve X₁(30). -/
theorem x1_classification :
    Nat.card (Aut (gammaDelta 30 (pmOne 30))) = 32 ∧
      ∀ u : Aut (gammaDelta 30 (pmOne 30)), IsModular u :=
  classification_of_row_eight card_middle

end
end Paper60.Row30
