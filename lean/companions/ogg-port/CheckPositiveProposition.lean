import CheckPositiveTransfer
import CheckPositiveMetric
import CheckPositiveApplications

/-! # The norm-difference case of Proposition 4.1

The positive real form on regular differentials and its dual on periods
supply a single trace-preserving matrix representation. In that representation
the two Hecke orientations are adjoint and all curve automorphisms are unitary.
The auxiliary Tate prime and the embedding of its coefficients are internal.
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
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)

local notation "Γ" => gammaDelta N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

/-- The intrinsic adjointness theorem, independent of the modular curve. -/
theorem positiveCorrespondencePairing (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F) :
    HasPositiveCorrespondencePairing F hfg :=
  Cauchy.hasPositiveCorrespondencePairing Cauchy.atlasTransfer F hfg

/-- Part (b) for prescribed compatible realizations of the automorphism. -/
theorem proposition41b (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + ℓ + 1)
  let : Fact p.Prime := ⟨hprime⟩
  have hpN : ¬ p ∣ N := fun h => (by omega : N < p).not_ge (Nat.le_of_dvd (NeZero.pos N) h)
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  exact proposition41b_of_pairing Δ hpN ℓ hg ι κ hs τ (by omega)
    (positiveCorrespondencePairing Fc (intermediateFourierFieldGenerators N Δ).2)
    hbig σ hσ u a hu

/-- Proposition 4.1(b) for every geometric automorphism. The one compact
realization of the given arithmetic automorphism works for every lift. -/
theorem proposition41b_arithmetic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ) (a : Ga) :
    ∃ u : Analytic.Aut Γ, AnalyticAutDescends N Δ ι u a ∧
      ∀ σ : Gal, levelCyclotomicCharacter N κ σ = primeDiamond hg →
        MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨u, hu⟩ := exists_analyticAutDescends N Δ ι a
  exact ⟨u, hu, fun σ hσ => proposition41b Δ ℓ hg ι κ hs hbig σ hσ u a hu⟩

/-- The compact analytic version in the genus range of Theorem 1.1. -/
theorem proposition41b_analytic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hgen : 2 ≤ Analytic.genus Γ)
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)
    (u : Analytic.Aut Γ) :
    ∃ a : Ga, AnalyticAutDescends N Δ ι u a ∧
      ∀ σ : Gal, levelCyclotomicCharacter N κ σ = primeDiamond hg →
        MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨a, hu, _⟩ := existsUnique_arithmeticAutDescends N Δ ι hgen u
  exact ⟨a, hu, fun σ hσ => proposition41b Δ ℓ hg ι κ hs hbig σ hσ u a hu⟩

local instance : CompactSpace (Analytic.Curve Γ) :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "smallCM" => 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus Γ
local notation "Sℓ" => (LinearMap.trace ℂ (SH Γ)
  (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg))).re

/-- Proposition 4.1, with the three alternatives in manuscript order.
The numerical CM-dimension hypothesis is needed only in (a) and (c). -/
theorem proposition41 (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : (smallCM ∧ ((ℓ : ℝ) + 1)^2 < Sℓ) ∨
      ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ ∨
      (smallCM ∧ 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve Γ))))
    (a : Ga) :
    ∃ u : Analytic.Aut Γ, AnalyticAutDescends N Δ ι u a ∧
      ∀ σ : Gal, levelCyclotomicCharacter N κ σ = primeDiamond hg →
        MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨u, hu⟩ := exists_analyticAutDescends N Δ ι a
  refine ⟨u, hu, fun σ hσ => ?_⟩
  rcases h with ⟨hcm, hS⟩ | hdiff | ⟨hcm, hgon⟩
  · exact proposition41a Δ ℓ hg ι κ hcm hs hS σ hσ u a hu
  · exact proposition41b Δ ℓ hg ι κ hs hdiff σ hσ u a hu
  · exact proposition41c Δ ℓ hg ι κ hcm hs hgon σ hσ u a hu

#print axioms positiveCorrespondencePairing
#print axioms proposition41b
#print axioms proposition41b_arithmetic
#print axioms proposition41b_analytic
#print axioms proposition41

end
end Paper60.OggPort
