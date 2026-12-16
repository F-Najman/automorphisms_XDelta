import CheckPositiveCorrespondences
import CheckPositivePeriodArithmetic
import CheckAnalyticAutRealization
import CheckIntersectionApplications

/-! # Proposition 4.1(b) from a positive form on regular differentials

The two Hecke orientations give adjoint operators in the same realization
in which the inverse of each arithmetic automorphism gives its adjoint.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical TensorProduct Matrix
open TauCeti.RiemannSurface Paper60.Hecke Paper60.GonalityBridge TauCeti.AlgebraicGeometry

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)

local notation "Γ" => gammaDelta N Δ
local notation "Fq" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fc" => laurentBaseChange ℂ Fq
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "Ja" => JH N Δ
local notation "Jc" => Pic0 ℂ Fc
local notation "c" => complexFourierPicardConorm ι Fq (intermediateFourierFieldGenerators N Δ)
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "P" => complexHeckePicardFor N Δ ℓ

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

section
variable (k : Type) [Field k] [Algebra ℤ_[p] k]
local notation "W" => k ⊗[ℤ_[p]] TateModule p Ja
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "Rc" => fun u : AddMonoid.End Jc => (TateModule.rep p Jc (AddMonoid.End Jc) u).baseChange k

include ι in
/-- One basis comparison suffices for both the transpose Hecke operator
and every automorphism of the arithmetic Fourier field. -/
theorem exists_positive_hecke_rep (τ : k ≃+* ℂ)
    (hpair : HasPositiveCorrespondencePairing Fc (intermediateFourierFieldGenerators N Δ).2) :
    ∃ (m : ℕ) (ρ : Module.End k W →+* Matrix (Fin m) (Fin m) ℂ),
      (∀ f, (ρ f).trace = τ (LinearMap.trace k W f)) ∧ (ρ B)ᴴ = ρ T ∧
      ∀ a : Ga, (ρ (act a))ᴴ = ρ (act a⁻¹) := by
  obtain ⟨m, ρ, htr, hcorr, haut⟩ := exists_positive_picard_rep Fc
    (intermediateFourierFieldGenerators N Δ).2 p k τ hpair
  obtain ⟨ρ', htr', hcompat⟩ := exists_positive_period_rep_arithmetic N Δ ι p k τ ρ htr
  have hc (u : AddMonoid.End Jc) (v : AddMonoid.End Ja)
      (huv : ∀ x, u (c x) = c (v x)) :
      ρ' ((JH.tateEnd N Δ p v).baseChange k) = ρ (Rc u) := by
    have he : JH.tateEnd N Δ p v = TateModule.rep p Ja (AddMonoid.End Ja) v := by
      apply LinearMap.ext
      intro z
      rfl
    rw [he]
    exact hcompat u v huv
  refine ⟨m, ρ', htr', ?_, ?_⟩
  · rw [bareHeckeTate_eq_baseChange, standardHeckeTate_eq_baseChange,
      hc (P α β) (inverseDiamondHecke Δ hg) (complexHeckePicardFor_forward N Δ ℓ hg ι),
      hc (P β α) (heckeOperatorHAlong ℚbar N Δ ℓ) (complexHeckePicardFor_backward N Δ ℓ ι)]
    let _ := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
    exact hcorr Lc (heckeTopFourierFieldGenerators N Δ ℓ).2 α β
      (complexHecke_isIntegral N Δ ℓ α) (complexHecke_isIntegral N Δ ℓ β)
      (complexHecke_fundamentalIdentityAlong N Δ ℓ α _)
      (complexHecke_fundamentalIdentityAlong N Δ ℓ β _)
      (complexHecke_finiteAlong N Δ ℓ α) (complexHecke_finiteAlong N Δ ℓ β)
      (complexHecke_normFormulaAlong N Δ ℓ α _) (complexHecke_normFormulaAlong N Δ ℓ β _)
  · intro a
    obtain ⟨U, hU⟩ := exists_complexAut_extends N Δ ι a⁻¹
    have h₁ (x : Ja) : U • c x = c (a⁻¹ • x) :=
      (complexFourierPicardConorm_smul ι Fq (intermediateFourierFieldGenerators N Δ)
        a⁻¹ U hU x).symm
    have h₂ (x : Ja) : U⁻¹ • c x = c (a • x) := by
      rw [inv_smul_eq_iff, h₁, inv_smul_smul]
    unfold intermediateJacobianAutTate
    rw [inv_inv, hc (DistribSMul.toAddMonoidHom Jc U)
      (DistribSMul.toAddMonoidHom Ja a⁻¹) h₁, hc (DistribSMul.toAddMonoidHom Jc U⁻¹)
      (DistribSMul.toAddMonoidHom Ja a) h₂]
    exact haut U

end

include hp in
/-- Proposition 4.1(b) given the intrinsic positive form on regular
differentials of the complex Fourier field. -/
theorem proposition41b_of_pairing (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (τ : PadicAlgCl p ≃+* ℂ) (hne : ℓ ≠ p)
    (hpair : HasPositiveCorrespondencePairing Fc (intermediateFourierFieldGenerators N Δ).2)
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨m, ρ, htr, hT, hact⟩ :=
    exists_positive_hecke_rep (p := p) Δ ℓ hg ι (PadicAlgCl p) τ hpair
  exact proposition41b_of_adjoints Δ hp ℓ hg ι κ hs τ hne ρ htr hT hact hbig σ hσ u a hu

#print axioms exists_positive_hecke_rep
#print axioms proposition41b_of_pairing

end
end Paper60.OggPort
