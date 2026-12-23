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

/-- Generation by the two projections is invariant under compatible
identifications of both function fields. -/
theorem transfer_generation {k A B C D : Type} [Field k] [Field A] [Field B] [Field C] [Field D]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (e : A ≃ₐ[k] B) (f : C ≃ₐ[k] D) (a b : A →ₐ[k] C) (c d : B →ₐ[k] D)
    (ha : ∀ x, f (a x) = c (e x)) (hb : ∀ x, f (b x) = d (e x))
    (h : IntermediateField.adjoin k (Set.range c ∪ Set.range d) = ⊤) :
    IntermediateField.adjoin k (Set.range a ∪ Set.range b) = ⊤ := by
  apply IntermediateField.map_injective f.toAlgHom
  have hr (m : A →ₐ[k] C) (n : B →ₐ[k] D) (hm : ∀ x, f (m x) = n (e x)) :
      f.toAlgHom '' Set.range m = Set.range n := by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,(hm x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective x
      exact ⟨_,⟨x,rfl⟩,hm x⟩
  rw [IntermediateField.adjoin_map, Set.image_union, hr _ _ ha, hr _ _ hb,
    IntermediateField.map_top, AlgEquiv.fieldRange_eq_top, h]

end Paper60.Weighted
