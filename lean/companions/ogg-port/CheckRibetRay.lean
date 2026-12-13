import CheckRibetWeights
import Paper60.CMBridgeWork.ThetaForwardCusps
import Paper60.SectionSeven.Ribet

/-! # The remaining ray condition and the results it would give in §§6–7 -/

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
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField MatrixGroups

namespace Ribet

/-- At split primes one must choose which prime ideal receives which
Galois value. At inert primes there is no choice. On integral generators
congruent to one modulo f the product must have the given infinity type.
The test can exclude the primes of b. Only f enters the level bound. -/
def RayBound {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {D : ℕ}
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    (N : ℕ) {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
    (ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ) : Prop :=
  ∃ (b f : Ideal (𝓞 K)) (flip : ℕ → Bool), b ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≤ f ∧
    D * absNorm f ∣ N ∧ RayRelation σ b f (weight hd κ ι ψ flip)

/-- Open input. One auxiliary prime and one embedding suffice for each
newform. No ideal character or equality of modular forms is requested. -/
def Reciprocity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
      (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
      (N : ℕ+) (g : Newform N 2), HasCMBy g D →
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p),
      ∀ ψ, CMFrobenius hd κ g p ι.toRingHom ψ → RayBound σ hd κ N ι ψ

theorem Reciprocity.modulus (h : Reciprocity) : RibetModulus := by
  intro K _ _ σ D hK hD N g hg
  have hd : Int.IsFundamentalDiscr (-(D : ℤ)) := hD ▸ isFundamentalDiscr_discr hK
  have : NeZero (-(D : ℤ)).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (hD ▸ discr_ne_zero K)⟩
  let κ := IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (-(D : ℤ)).natAbs ℚ) (M := ℚbar)
  obtain ⟨p,hp,ι,hr⟩ := h K σ D hK hD hd κ N g hg
  obtain ⟨ψ,hψ⟩ := exists_cmFrobenius hd κ g p hg ι.toRingHom
  obtain ⟨b,f,flip,hb,ht,hle,hf,hrel⟩ := hr ψ hψ
  obtain ⟨ξ,he⟩ := match_of_ray hd κ hψ hK hD hb ht hle hrel
  exact ⟨f,ξ,hf,he⟩

/-- The upper-bound argument needs no theta transformation law. -/
theorem Reciprocity.cm_upper (h : Reciprocity) {N : ℕ} [NeZero N]
    {χ : (ZMod N)ˣ →* ℂˣ} (he : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ :=
  cm_upper_of_modulus h.modulus he

theorem Reciprocity.sectionSeven (h : Reciprocity) (N : ℕ) [NeZero N] (hn : 200 < N)
    (hex : N ∉ Levels.exactLevels) (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) + 1 <
      Analytic.genus (gammaDelta N Δ) :=
  SectionSeven.cm_inequality_gammaDelta_of_ribetModulus h.modulus N hn hex Δ hs

theorem Reciprocity.heckeRibet (h : Reciprocity) (ht : ThetaTransformationLaw)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {D : ℕ}
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) : HeckeRibet K σ D :=
  heckeRibet_iff_transformation_and_modulus.mpr ⟨ht,h.modulus⟩ K σ D hK hD

theorem Reciprocity.count (h : Reciprocity) (ht : ThetaTransformationLaw) :
    DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_transformation ht h.modulus

#print axioms Reciprocity.modulus
#print axioms Reciprocity.cm_upper
#print axioms Reciprocity.sectionSeven
#print axioms Reciprocity.heckeRibet
#print axioms Reciprocity.count

end Ribet
end
end Paper60.OggPort
