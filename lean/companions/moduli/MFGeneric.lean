import MarkedAgreement

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

open TopologicalSpace

section Generic

variable {X Y : Scheme.{0}}

theorem generic_ext [AlgebraicGeometry.IsIntegral X] [Y.IsSeparated]
    {f g : X ⟶ Y} (h : X.fromSpecStalk (genericPoint X) ≫ f =
      X.fromSpecStalk (genericPoint X) ≫ g) : f = g := by
  have : IsDominant (X.fromSpecStalk (genericPoint X)) := by
    refine ⟨?_⟩
    have hη : genericPoint X ∈ Set.range (X.fromSpecStalk (genericPoint X)) :=
      ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
    exact (show Dense ({genericPoint X} : Set X) from
      dense_iff_closure_eq.mpr (genericPoint_spec X).def).mono (Set.singleton_subset_iff.mpr hη)
  exact ext_of_isDominant _ h

theorem maps_generic [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [Surjective f] : f (genericPoint X) = genericPoint Y := by
  obtain ⟨x,hx⟩ := f.surjective (genericPoint Y)
  refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
  rw [← hx]
  exact (genericPoint_specializes x).map f.continuous

theorem generic_of_sections (f : X ⟶ Y) (x : X) (y : Y) (he : f x = y)
    (φ : Y.presheaf.stalk y →+* X.presheaf.stalk x)
    (ha : ∀ (U : Y.Opens) (hy : y ∈ U) (s : Γ(Y,U)),
      φ (Y.presheaf.germ U y hy s) =
        X.presheaf.germ (f ⁻¹ᵁ U) x (f.mem_preimage.mpr (he.symm ▸ hy)) (f.app U s)) :
    X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ Y.fromSpecStalk y := by
  subst y
  have hg : f.stalkMap x = CommRingCat.ofHom φ := by
    ext z
    obtain ⟨U,hu,s,rfl⟩ := Y.presheaf.exists_germ_eq z
    exact (f.germ_stalkMap_apply U x hu s).trans (ha U hu s).symm
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, hg]

theorem separated {k : Type} [Field k] (p : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] : Y.IsSeparated :=
  ⟨by rw [← terminal.comp_from p]; infer_instance⟩

end Generic

end Paper60.Forget
