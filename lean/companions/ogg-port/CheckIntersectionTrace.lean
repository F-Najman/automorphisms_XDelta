import CheckIntersectionComplex
import CheckIntersectionDifferential

/-! # The mixed Hecke trace as an integer defined by regular differentials

For the intersection calculation we can work entirely over ℂ. The
ordered Picard product is the same at every auxiliary prime. The two
terms of the mixed trace agree by Weil adjointness.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped TensorProduct Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => translatedProjection N Δ ℓ
local notation "W" => ↥(regularDifferentials ℂ Fc)

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

/-- Differential action of a translated bare correspondence. -/
def translatedDifferential (v : Aut) : Module.End ℂ W :=
  regularDifferentialCorrespondence Fc Lc (intermediateFourierFieldGenerators N Δ).2
    α (β v) (complexHecke_isIntegral N Δ ℓ α)
    (complexHecke_isIntegral N Δ ℓ (β v)) (complexHecke_finiteAlong N Δ ℓ (β v))

/-- The holomorphic part of one cross trace. -/
def heckeCrossDifferentialTrace (u v : Aut) : ℂ :=
  LinearMap.trace ℂ W (translatedDifferential N Δ ℓ (transposeTarget N Δ ℓ hg u) *
    translatedDifferential N Δ ℓ v)

theorem heckeCrossTateTrace_integral (u v : Aut) :
    ∃ z : ℤ, (z : ℝ) = 2 * (heckeCrossDifferentialTrace N Δ ℓ hg u v).re ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], heckeCrossTateTrace N Δ p ℓ hg u v = (z : ℤ_[p]) := by
  let w := transposeTarget N Δ ℓ hg u
  let hα := complexHecke_isIntegral N Δ ℓ α
  let hFI := complexHecke_fundamentalIdentityAlong N Δ ℓ α hα
  let hfin (x : Aut) := complexHecke_finiteAlong N Δ ℓ (β x)
  let hn (x : Aut) := complexHecke_normFormulaAlong N Δ ℓ (β x) (hfin x)
  exact trace_tate_correspondence_mul Fc Lc (intermediateFourierFieldGenerators N Δ).2
    α (β w) α (β v) hα (complexHecke_isIntegral N Δ ℓ (β w)) hα
    (complexHecke_isIntegral N Δ ℓ (β v)) hFI (hfin w) (hn w) hFI (hfin v) (hn v)

local notation "D" => arithmeticDiamond N Δ
variable (ι : ℚbar →ₐ[ℚ] ℂ)

/-- A single integer determines the two-term mixed trace at every
auxiliary prime and after every scalar extension. -/
theorem mixedHeckeTrace_integral (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b) :
    ∃ z : ℤ, (z : ℝ) = 2 * (heckeCrossDifferentialTrace N Δ ℓ hg u v).re ∧
      ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k],
        let T := intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
        let act := intermediateJacobianAutTate N Δ p k
        mixedHeckeTrace (act (D (primeDiamond hg)) * T) T
          (act a) (act a⁻¹) (act b) (act b⁻¹) = 2 * (z : k) := by
  obtain ⟨z, hz, ht⟩ := heckeCrossTateTrace_integral N Δ ℓ hg u v
  refine ⟨z, hz, ?_⟩
  intro p _ k _ _
  dsimp only
  rw [mixedHeckeTrace_eq_crossTateTrace N Δ p k ℓ hg ι hs hu hv, ht, map_intCast]

/-- The remaining complex fixed-point calculation. The left side is
a sum on the Hecke cover and a trace on the base curve. -/
def HeckeHolomorphicIntersection : Prop :=
  ∀ (u v : Aut), {P : X | ∃ Q, Q ∈ (pointDivisor N ℓ Δ hg P).support ∧
    v Q ∈ (pointDivisor N ℓ Δ hg (u P)).support}.Finite →
    (heckeIntersectionNumber N Δ ℓ hg u v : ℝ) +
      2 * (heckeCrossDifferentialTrace N Δ ℓ hg u v).re = 2 * ((ℓ : ℝ) + 1)^2

theorem finiteHeckeIntersectionFormula_of_holomorphic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : HeckeHolomorphicIntersection N Δ ℓ hg) (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Algebra ℤ_[p] k] :
    FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι := by
  apply finiteHeckeIntersectionFormula_of_traceIdentity
  intro u v a b hu hv hfin
  obtain ⟨z, hz, ht⟩ := mixedHeckeTrace_integral N Δ ℓ hg ι hs hu hv
  have hr := h u v hfin
  rw [← hz] at hr
  have hi : (heckeIntersectionNumber N Δ ℓ hg u v : ℤ) + z = 2 * ((ℓ : ℤ) + 1)^2 := by
    exact_mod_cast hr
  have ht' := ht p k
  dsimp only at ht' ⊢
  rw [ht']
  have hk := congrArg (Int.castRingHom k) hi
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    Int.coe_castRingHom] at hk
  linear_combination 2 * hk

#print axioms heckeCrossTateTrace_integral
#print axioms mixedHeckeTrace_integral
#print axioms finiteHeckeIntersectionFormula_of_holomorphic

end
end Paper60.OggPort
