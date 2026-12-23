import ArithmeticDescent
import Theorems.Thm_ModularCurve_qExpFunctionFieldC_gammaH_sup_adjoin_qExpand_jqModC_eq_qExpFunctionFieldC_gammaH_inf_gamma0_of_not_dvd

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge Paper60.OggHecke
open ModularCurve AlgebraicCurve
open scoped Classical

noncomputable section
namespace Paper60.Weighted

theorem generated_by_two_ranges {k R M : Type} [Field k] [Field R] [Field M]
    [Algebra k R] [Algebra k M] {U : IntermediateField k M}
    (A B : R →ₐ[k] U) (d : R ≃ₐ[k] R)
    (h : ∀ E : IntermediateField k M, (∀ x, (A x).val ∈ E) →
      (∀ x, (B x).val ∈ E) → U ≤ E) :
    IntermediateField.adjoin k (Set.range A ∪ Set.range (B.comp d.toAlgHom)) = ⊤ := by
  let K := IntermediateField.adjoin k (Set.range A ∪ Set.range (B.comp d.toAlgHom))
  have hi : U ≤ K.map U.val := by
    apply h
    · intro x
      exact ⟨A x, IntermediateField.subset_adjoin k _ (.inl ⟨x,rfl⟩),rfl⟩
    · intro x
      obtain ⟨y,rfl⟩ := d.surjective x
      exact ⟨B (d y), IntermediateField.subset_adjoin k _ (.inr ⟨y,rfl⟩),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := (IntermediateField.mem_map K).mp (hi x.property)
  have he' : y = x := Subtype.ext he
  exact he' ▸ hy

end Paper60.Weighted
