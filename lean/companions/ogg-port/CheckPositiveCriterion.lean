import CheckPositiveProposition
import CheckMarkedHeckeCriterion

/-! # The modularity criterion from Proposition 4.1

Undo the output diamond in the marked correspondence. In the unmarked
identity the next automorphism then realizes the ordinary Galois conjugate.
Iterating stays among arithmetic automorphisms, with no need to descend
arbitrary automorphisms of a low-genus complex curve.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical Manifold
open TauCeti.RiemannSurface Paper60.Hecke Paper60.GonalityBridge TauCeti.AlgebraicGeometry

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "D" => pointDivisor N ℓ Δ hg
local notation "T" => divisorOperator N ℓ Δ hg

/-- In unmarked coordinates, remove the output diamond on both sides.
Its conjugation cancels the cyclotomic diamond exactly. -/
theorem unmarked_of_marked (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (h : MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a) :
    ∃ v : Analytic.Aut Γ, AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ σ a) ∧
      ∀ P : X, D (u P) = WeilDivisor.pushforward v (D P) := by
  obtain ⟨w, hw, hD⟩ := h
  let γ := goodPrimeDiamondRepresentative N ℓ hg
  let δ := analyticDiamond N Δ γ
  refine ⟨(δ.trans w).trans δ.symm, ?_, ?_⟩
  · have H := analyticDiamondConjugate_descends N Δ ι γ _ (goodPrimeDiamondRepresentative_label N ℓ hg) hw
    rw [cyclotomicDiamondConj, hσ, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      mul_assoc, inv_mul_cancel, mul_one] at H
    exact H
  · intro P
    have H := congrArg (WeilDivisor.pushforward δ.symm) (hD P)
    unfold markedAnalyticHeckePointDivisor at H
    change WeilDivisor.pushforward δ.symm (WeilDivisor.pushforward δ (D (u P))) =
      WeilDivisor.pushforward δ.symm (WeilDivisor.pushforward w (WeilDivisor.pushforward δ (D P))) at H
    have hcancel : (δ.symm : X → X) ∘ (δ : X → X) = id :=
      funext fun x => δ.symm_apply_apply x
    rw [← AddMonoidHom.comp_apply, ← WeilDivisor.pushforward_comp,
      hcancel, WeilDivisor.pushforward_id,
      ← AddMonoidHom.comp_apply (WeilDivisor.pushforward w), ← WeilDivisor.pushforward_comp,
      ← AddMonoidHom.comp_apply (WeilDivisor.pushforward δ.symm), ← WeilDivisor.pushforward_comp] at H
    exact H

/-- One prescribed lift works throughout the iteration. -/
theorem modular_of_arithmetic_correspondences (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (h : ∀ a : Ga, ∃ u : Analytic.Aut Γ, AnalyticAutDescends N Δ ι u a ∧
      MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a) : ∀ a : Ga, IsFourierModular N Δ ι a := by
  choose u hu hmark using h
  let c := arithmeticAutGaloisConj N Δ σ
  have step (a : Ga) (P : X) : D (u a P) = WeilDivisor.pushforward (u (c a)) (D P) := by
    obtain ⟨v, hv, he⟩ := unmarked_of_marked Δ ℓ hg ι κ σ hσ (u a) a (hmark a)
    rw [← analyticAut_eq_of_common_descent N Δ ι hv (hu (c a))]
    exact he P
  have hd (a : Ga) (E : WeilDivisor X) :
      T (WeilDivisor.pushforward (u a) E) = WeilDivisor.pushforward (u (c a)) (T E) := by
    induction E using WeilDivisor.induction_add_ofPoint with
    | zero => simp
    | add_ofPoint E P =>
      simp only [map_add, WeilDivisor.pushforward_ofPoint, divisorOperator_ofPoint, step,
        add_right_cancel_iff]
  intro a
  refine ⟨u a⁻¹, hu a⁻¹, MarkedHecke.modular_of_iterateIdentity N ℓ Δ hg hs _
    (fun n => u ((c^[n]) a⁻¹)) ?_⟩
  intro n P
  induction n with
  | zero => exact (WeilDivisor.pushforward_ofPoint (u a⁻¹) P).symm
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, hd]

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local notation "smallCM" => 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus Γ
local notation "Sℓ" => (LinearMap.trace ℂ (SH Γ)
  (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg))).re

/-- The §5 criterion with all three alternatives of Proposition 4.1. -/
theorem modularityCriterion (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : (smallCM ∧ ((ℓ : ℝ) + 1)^2 < Sℓ) ∨
      ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ ∨
      (smallCM ∧ 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))) :
    ∀ a : Ga, IsFourierModular N Δ ι a := by
  let κ₀ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  obtain ⟨σ, hσ⟩ := levelCyclotomicCharacter_surjective N κ₀ (primeDiamond hg)
  refine modular_of_arithmetic_correspondences Δ ℓ hg ι κ₀ hs σ hσ ?_
  intro a
  obtain ⟨u, hu, hi⟩ := proposition41 Δ ℓ hg ι κ₀ hs h a
  exact ⟨u, hu, hi σ hσ⟩

include hg in
/-- In particular, (b) suffices on its own. -/
theorem modular_of_norm_difference (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ) :
    ∀ a : Ga, IsFourierModular N Δ ι a :=
  modularityCriterion Δ ℓ hg ι hs (.inr (.inl hbig))

/-- Analytic formulation for the curves in the range of Theorem 1.1. -/
theorem modularityCriterion_analytic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hgen : 2 ≤ Analytic.genus Γ)
    (h : (smallCM ∧ ((ℓ : ℝ) + 1)^2 < Sℓ) ∨
      ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ ∨
      (smallCM ∧ 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))) :
    ∀ u : Analytic.Aut Γ, Analytic.IsModular u := by
  let i : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact (fourier_all_modular_iff N Δ i hgen).mp (modularityCriterion Δ ℓ hg i hs h)

#print axioms modularityCriterion_analytic
#print axioms unmarked_of_marked
#print axioms modular_of_arithmetic_correspondences
#print axioms modularityCriterion
#print axioms modular_of_norm_difference

end
end Paper60.OggPort
