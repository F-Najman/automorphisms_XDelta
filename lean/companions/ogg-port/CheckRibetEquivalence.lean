import CheckRibetRelabel
import CheckRibetCriterion
import Paper60.CMBridgeWork.ThetaTransformation

/-! # Exact arithmetic criterion for the weight-two CM correspondence

A single bounded ray relation, for any choice of auxiliary prime, suffices.
Conversely a match recovers the relation simultaneously for all choices.
The two local ramification conditions give a sufficient criterion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section
local notation "ℚbar" => AlgebraicClosure ℚ
open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField Classical

namespace Ribet
variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2} {σ : K →+* ℂ}

theorem rayBound_iff_match (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) :
    RayBound σ hd κ N ι ψ ↔
      ∃ (f : Ideal (𝓞 K)) (ξ : HeckeChar K σ f), D * absNorm f ∣ N ∧ MatchesAway g ξ := by
  constructor
  · rintro ⟨b,f,l,hb,ht,hle,hf,hr⟩
    obtain ⟨ξ,he⟩ := match_of_ray hd κ hg hK hD hb ht hle hr
    exact ⟨f,ξ,hf,he⟩
  · rintro ⟨f,ξ,hf,hm⟩
    exact rayBound_of_match hd κ hg hK hD hf hm

theorem reciprocity_iff_modulus : Reciprocity ↔ RibetModulus := by
  refine ⟨Reciprocity.modulus, ?_⟩
  intro h K _ _ σ D hK hD hd _ κ N g hg
  obtain ⟨ι,_,_⟩ := exists_cmFrobenius_equiv hd κ g 2 hg
  exact ⟨2,inferInstance,ι,fun _ hψ => (rayBound_iff_match hd κ hψ hK hD).mpr
    (h K σ D hK hD N g hg)⟩

theorem heckeRibet_iff_reciprocity :
    (∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
      Module.finrank ℚ K = 2 → discr K = -(D : ℤ) → HeckeRibet K σ D) ↔ Reciprocity :=
  heckeRibet_iff_ribetModulus.trans reciprocity_iff_modulus.symm

theorem LocalInput.reciprocity (h : LocalInput) : Reciprocity :=
  reciprocity_iff_modulus.mpr h.modulus

omit [NeZero (-(D : ℤ)).natAbs] in
theorem LocalInput.heckeRibet (h : LocalInput) (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) : HeckeRibet K σ D :=
  heckeRibet_iff_reciprocity.mpr h.reciprocity K σ D hK hD

theorem LocalInput.count (h : LocalInput) : DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_modulus h.modulus

#print axioms rayBound_iff_match
#print axioms reciprocity_iff_modulus
#print axioms heckeRibet_iff_reciprocity
#print axioms LocalInput.reciprocity
#print axioms LocalInput.heckeRibet
#print axioms LocalInput.count

end Ribet
end
end Paper60.OggPort
