import CheckPositiveCriterion
import CheckScanTrace
import CheckScanTotal
import CheckScanKernels

/-! # Acceptance of the character-by-character Hecke scan

The input operators act on actual cusp spaces. The auxiliary space for
each character is a sum of simultaneous kernels at inert primes through
60. The upper bound on its trace enters the norm difference twice.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical
open Paper60.GonalityBridge TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "Γ" => gammaDelta N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "ℚbar" => AlgebraicClosure ℚ

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

theorem normOp_preserves_scan (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    ∀ x ∈ scanSpace N χ, normOp N ℓ hg x ∈ scanSpace N χ := by
  intro x hx
  let t : {q : ℕ // q.Prime ∧ q.Coprime N} :=
    ⟨ℓ, Fact.out, (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg⟩
  have hh := scanSpace_stable N χ (Sum.inr t)
  exact scanSpace_stable N χ (Sum.inl (primeDiamond hg)⁻¹) (hh (hh hx))

/-- The scan uses the dimension of a sum, so it does not double count
forms killed at the inert primes of two different quadratic fields. -/
def dimensionBound : ℕ := ∑ χ : deltaCharacters Δ, Module.finrank ℂ (scanSpace N χ.val)

def fullTrace : ℝ :=
  ∑ χ : deltaCharacters Δ,
    (LinearMap.trace ℂ (actualSpace N χ.val)
      ((normOp N ℓ hg).restrict (normOp_preserves_actual N χ.val ℓ hg))).re

def cmTraceBound : ℝ :=
  ∑ χ : deltaCharacters Δ,
    (LinearMap.trace ℂ (scanSpace N χ.val)
      ((normOp N ℓ hg).restrict (normOp_preserves_scan N χ.val ℓ hg))).re

theorem dimension_le :
    Module.finrank ℂ (cmSubspaceDelta N Δ) ≤ dimensionBound Δ := by
  rw [dimension_sum]
  exact Finset.sum_le_sum fun χ _ => finrank_cmSubspace_le_scanSpace N χ.val

theorem trace_sum :
    fullTrace Δ ℓ hg = classicalNonCMNorm Δ ℓ + classicalCMNorm Δ ℓ := by
  rw [total_norm_sum]
  unfold fullTrace
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [trace_actual, Complex.ofReal_re]

theorem cm_trace_bound : classicalCMNorm Δ ℓ ≤ cmTraceBound Δ ℓ hg := by
  rw [cm_norm_sum]
  exact Finset.sum_le_sum fun χ _ => cm_trace_le N χ.val ℓ hg (scanSpace N χ.val)
    (cmSubspace_le_scanSpace N χ.val) (normOp_preserves_scan N χ.val ℓ hg)

theorem trace_comparison :
    fullTrace Δ ℓ hg =
      (LinearMap.trace ℂ (SH Γ)
        (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
          ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg))).re :=
  (trace_sum Δ ℓ hg).trans (classicalNorms_sum Δ ℓ hg)

theorem difference_bound :
    fullTrace Δ ℓ hg - 2 * cmTraceBound Δ ℓ hg ≤
      classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ := by
  rw [trace_sum]
  linarith only [cm_trace_bound Δ ℓ hg]

local instance : CompactSpace (Analytic.Curve Γ) :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Sufficient inequalities for the scan at one good prime. -/
def passes : Prop :=
  (2 * dimensionBound Δ + 1 < Analytic.genus Γ ∧ ((ℓ : ℝ) + 1)^2 < fullTrace Δ ℓ hg) ∨
  ((ℓ : ℝ) + 1)^2 < fullTrace Δ ℓ hg - 2 * cmTraceBound Δ ℓ hg ∨
  (2 * dimensionBound Δ + 1 < Analytic.genus Γ ∧
    2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve Γ)))

/-- End-to-end implication of the three scan alternatives, with the
auxiliary spaces constructed from the finite lists of inert primes. -/
theorem modular_of_scan (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (h : passes Δ ℓ hg)
    (ι : ℚbar →ₐ[ℚ] ℂ) : ∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a := by
  apply modularityCriterion Δ ℓ hg ι hs
  have := dimension_le Δ
  rcases h with ⟨hd, ht⟩ | he | ⟨hd, hgon⟩
  · rw [trace_comparison] at ht
    exact .inl ⟨by omega, ht⟩
  · exact .inr (.inl (he.trans_le (difference_bound Δ ℓ hg)))
  · exact .inr (.inr ⟨by omega, hgon⟩)

#print axioms normOp_preserves_scan
#print axioms dimension_le
#print axioms trace_sum
#print axioms cm_trace_bound
#print axioms trace_comparison
#print axioms difference_bound
#print axioms modular_of_scan

end
end Paper60.OggPort.Scan
