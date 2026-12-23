import CheckIntersectionLevels
import CheckConductorDescentLifts

/-! # The trace tests in Proposition 4.1

The geometric intersection theorem supplies the full comparison for
parts (a) and (b). Only (b) uses a compatible positive adjoint.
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
local notation "K" => PadicAlgCl p
local notation "Γ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p K

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
variable (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ))
local notation "T" => intermediateHeckeTate N Δ p K ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace K W

local notation "Sℓ" => (LinearMap.trace ℂ (SH Γ)
  (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg))).re

include hcm in
/-- The strict norm test with the paper's CM bound. The sum of squared
eigenvalue norms is expressed as a basis-independent trace. -/
theorem proposition41a (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hbig : ((ℓ : ℝ) + 1)^2 < Sℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨r, hr, hprime⟩ := Nat.exists_infinite_primes (N + ℓ + 1)
  let : Fact r.Prime := ⟨hprime⟩
  have hrN : ¬ r ∣ N := fun h => (by omega : N < r).not_ge (Nat.le_of_dvd (NeZero.pos N) h)
  obtain ⟨_, _, _, _, _, b, _, _, _, _, h⟩ := exists_primitiveBasis_norm_trace N Δ
  have he := (h ℓ hg).1
  refine proposition41a_of_intersection Δ hrN ℓ hg ι κ hcm (by omega)
    (finiteHeckeIntersectionFormula N Δ ℓ hg hs ι r _) b _ he ?_ σ hσ u a hu
  rwa [sumSqOp_trace_eq_sum_norm_sq N Δ ℓ hg b _ he, Complex.ofReal_re] at hbig

include hcm in
/-- Part (a) for every compact analytic automorphism at every prescribed lift. -/
theorem proposition41a_analytic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hbig : ((ℓ : ℝ) + 1)^2 < Sℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (u : Analytic.Aut Γ) :
    ∃ a : Ga, AnalyticAutDescends N Δ ι u a ∧ MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨a, hu, _⟩ := existsUnique_arithmeticAutDescends N Δ ι (by omega) u
  exact ⟨a, hu, proposition41a Δ ℓ hg ι κ hcm hs hbig σ hσ u a hu⟩

include hp in
/-- Part (b) with the remaining adjoint hypotheses explicit. -/
theorem proposition41b_of_adjoints (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (τ : K ≃+* ℂ) (hne : ℓ ≠ p)
    {L : Type*} [Fintype L] [DecidableEq L] (ρ : Module.End K W →+* Matrix L L ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  exact proposition41b_of_intersection Δ hp ℓ hg ι κ τ hne
    (finiteHeckeIntersectionFormula N Δ ℓ hg hs ι p K) ρ htr hT hact hbig σ hσ u a hu

#print axioms proposition41a
#print axioms proposition41a_analytic
#print axioms proposition41b_of_adjoints

end
end Paper60.OggPort
