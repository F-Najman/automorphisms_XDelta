import CheckIntersectionTrace

/-! # The four projections of the intersection calculation

On the complex function fields the two correspondences are (α,β)
and (α ∘ u*, β ∘ v*). We keep the original projections for both
terms so that the trace can be evaluated directly on either fibre.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.RiemannSurface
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
local notation "K" => xHFunctionField N Δ
local notation "Fc" => laurentBaseChange ℂ K
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "Ja" => JH N Δ
local notation "Jc" => Pic0 ℂ Fc
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "P" => complexHeckePicardFor N Δ ℓ
local notation "W" => ↥(regularDifferentials ℂ Fc)

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

def firstTranslatedProjection (u : Aut) : Fc →ₐ[ℂ] Lc :=
  (α).comp (analyticAutComplex N Δ u).toAlgHom

local notation "A" => firstTranslatedProjection N Δ ℓ
local notation "B" => translatedProjection N Δ ℓ

variable (ι : ℚbar →ₐ[ℚ] ℂ)
local notation "c" => complexFourierPicardConorm ι K (intermediateFourierFieldGenerators N Δ)

include hg in
theorem complexHeckePicardFor_forward (x : Ja) : P α β (c x) = c (inverseDiamondHecke Δ hg x) := by
  let _ := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  obtain ⟨ha, hb, hP, hFI, hfin, hn, he⟩ := exists_heckeTransposeInputs Δ hg
  let _ := hP
  rw [← he]
  exact (complexFourierPicardConorm_heckeTranspose ι N Δ ℓ
    ha (complexHecke_isIntegral N Δ ℓ α) hb (complexHecke_isIntegral N Δ ℓ β)
    hFI (complexHecke_fundamentalIdentityAlong N Δ ℓ α _) hfin
    (complexHecke_finiteAlong N Δ ℓ β) hn (complexHecke_normFormulaAlong N Δ ℓ β _) x).symm

theorem complexHeckePicardFor_backward (x : Ja) :
    P β α (c x) = c (heckeOperatorHAlong ℚbar N Δ ℓ x) := by
  let _ := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  obtain ⟨h0, ha, hb, hP, hfin, hFI, hn⟩ :=
    (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out
  let _ := hP
  rw [heckeOperatorHAlong_eq h0 ha hb hFI hfin hn]
  exact (complexFourierPicardConorm_correspondence ι K
    (intermediateFourierFieldGenerators N Δ) (heckeTopFourierFieldGenerators N Δ ℓ)
    hb (complexHecke_isIntegral N Δ ℓ β) ha (complexHecke_isIntegral N Δ ℓ α)
    (complexFourierEmbedding_heckeBeta ι N Δ ℓ) (complexFourierEmbedding_heckeAlpha ι N Δ ℓ)
    hFI (complexHecke_fundamentalIdentityAlong N Δ ℓ β _) hfin
    (complexHecke_finiteAlong N Δ ℓ α) hn (complexHecke_normFormulaAlong N Δ ℓ α _) x).symm

theorem complexHeckePicardFor_translate (φ ψ : Fc →ₐ[ℂ] Lc)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b) (x y : Ja)
    (h : P φ ψ (c (a • x)) = c y) :
    P (φ.comp (analyticAutComplex N Δ u).toAlgHom)
      (ψ.comp (analyticAutComplex N Δ v).toAlgHom) (c x) = c (b⁻¹ • y) := by
  let _ := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let U := analyticAutComplex N Δ u
  let V := analyticAutComplex N Δ v
  have hc : c (a • x) = U • c x :=
    complexFourierPicardConorm_smul ι K (intermediateFourierFieldGenerators N Δ) a U hu x
  have hv' (z : Fa) : complexFourierEmbedding ι K (b⁻¹ z) =
      V⁻¹ (complexFourierEmbedding ι K z) := by
    apply V.injective
    change V (complexFourierEmbedding ι K (b.symm z)) =
      V (V.symm (complexFourierEmbedding ι K z))
    rw [AlgEquiv.apply_symm_apply]
    have hz := hv (b.symm z)
    rw [AlgEquiv.apply_symm_apply] at hz
    exact hz.symm
  have hd : c (b⁻¹ • y) = V⁻¹ • c y :=
    complexFourierPicardConorm_smul ι K (intermediateFourierFieldGenerators N Δ) b⁻¹ V⁻¹ hv' y
  have hpre : P (φ.comp U.toAlgHom) ψ (c x) = P φ ψ (U • c x) :=
    nativePicardCorrespondence_precompose φ ψ U
      (complexHecke_isIntegral N Δ ℓ φ) (complexHecke_isIntegral N Δ ℓ ψ)
      (complexHecke_isIntegral N Δ ℓ (φ.comp U.toAlgHom))
      (complexHecke_fundamentalIdentityAlong N Δ ℓ φ _)
      (complexHecke_fundamentalIdentityAlong N Δ ℓ _ _)
      (complexHecke_finiteAlong N Δ ℓ ψ) (complexHecke_normFormulaAlong N Δ ℓ ψ _) _
  rw [hd, ← h, hc, ← hpre]
  exact nativePicardCorrespondence_postcompose (φ.comp U.toAlgHom) ψ V
    (complexHecke_isIntegral N Δ ℓ _) (complexHecke_isIntegral N Δ ℓ _)
    (complexHecke_isIntegral N Δ ℓ _) (complexHecke_fundamentalIdentityAlong N Δ ℓ _ _)
    (complexHecke_finiteAlong N Δ ℓ _) (complexHecke_normFormulaAlong N Δ ℓ _ _)
    (complexHecke_finiteAlong N Δ ℓ _) (complexHecke_normFormulaAlong N Δ ℓ _ _) _


/-- Differential pullback on the second map followed by trace on the first. -/
def projectionDifferential (φ ψ : Fc →ₐ[ℂ] Lc) : Module.End ℂ W :=
  regularDifferentialCorrespondence Fc Lc (intermediateFourierFieldGenerators N Δ).2 φ ψ
    (complexHecke_isIntegral N Δ ℓ φ) (complexHecke_isIntegral N Δ ℓ ψ)
    (complexHecke_finiteAlong N Δ ℓ ψ)

local notation "d" => projectionDifferential N Δ ℓ

/-- The two holomorphic traces for the two directions of incidence. -/
def intersectionDifferentialSum (u v : Aut) : ℂ :=
  LinearMap.trace ℂ W (d β α * d (A u) (B v)) +
  LinearMap.trace ℂ W (d α β * d (B v) (A u))

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
local notation "V" => k ⊗[ℤ_[p]] TateModule p Ja
local notation "tr" => LinearMap.trace k V
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "H" => act (D (primeDiamond hg)) * T
local notation "act₀" => fun a : Ga => JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom Ja a⁻¹)
local notation "T₀" => JH.tateEnd N Δ p (heckeOperatorHAlong ℚbar N Δ ℓ)
local notation "H₀" => JH.tateEnd N Δ p (inverseDiamondHecke Δ hg)

include ι in
private theorem projection_trace_integral (φ ψ η θ : Fc →ₐ[ℂ] Lc)
    (f : Module.End ℤ_[p] (TateModule p Ja))
    (hf : ∀ (x : TateModule p Ja) (n : ℕ),
      P φ ψ (P η θ (c ((x : ℕ → Ja) n))) = c (((f x) : ℕ → Ja) n)) :
    ∃ z : ℤ, (z : ℝ) = 2 * (LinearMap.trace ℂ W (d φ ψ * d η θ)).re ∧
      tr (f.baseChange k) = (z : k) := by
  let _ := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let _ := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  obtain ⟨z, hz, he⟩ := trace_tate_correspondence_mul Fc Lc
    (intermediateFourierFieldGenerators N Δ).2 φ ψ η θ
    (complexHecke_isIntegral N Δ ℓ φ) (complexHecke_isIntegral N Δ ℓ ψ)
    (complexHecke_isIntegral N Δ ℓ η) (complexHecke_isIntegral N Δ ℓ θ)
    (complexHecke_fundamentalIdentityAlong N Δ ℓ φ _)
    (complexHecke_finiteAlong N Δ ℓ ψ) (complexHecke_normFormulaAlong N Δ ℓ ψ _)
    (complexHecke_fundamentalIdentityAlong N Δ ℓ η _)
    (complexHecke_finiteAlong N Δ ℓ θ) (complexHecke_normFormulaAlong N Δ ℓ θ _)
  let e : TateModule p Ja ≃ₗ[ℤ_[p]] TateModule p Jc :=
    PeriodTate.tateEquivOfInjective c
      (complexFourierPicardConorm_injective ι K (intermediateFourierFieldGenerators N Δ))
      (fun y hy => by
        obtain ⟨n, hn, hn'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
        obtain ⟨x, _, hx⟩ := complexFourierPicardConorm_surjectiveOn_torsion ι K
          (intermediateFourierFieldGenerators N Δ) n hn.ne' y hn'
        exact ⟨x, hx⟩)
  let u := TateModule.rep p Jc (AddMonoid.End Jc) (P φ ψ * P η θ)
  have he' : LinearMap.trace ℤ_[p] (TateModule p Jc) u = (z : ℤ_[p]) := he p
  refine ⟨z, hz, ?_⟩
  rw [trace_baseChange_of_intertwines e f u (fun x => Subtype.ext (funext fun n => hf x n)),
    he', map_intCast]

/-- On the two complex projections the arithmetic mixed trace is twice
the real part of the sum of differential traces. -/
theorem mixedHeckeTrace_eq_projection_traces
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b) :
    ∃ z : ℤ, (z : ℝ) = 2 * (intersectionDifferentialSum N Δ ℓ u v).re ∧
      mixedHeckeTrace H T (act a) (act a⁻¹) (act b) (act b⁻¹) = (z : k) := by
  let f := T₀ * (act₀ b * (H₀ * act₀ a⁻¹))
  let g := H₀ * (act₀ a * (T₀ * act₀ b⁻¹))
  have h₁ (y : Ja) : P β α (P (A u) (B v) (c y)) =
      c (heckeOperatorHAlong ℚbar N Δ ℓ (b⁻¹ • (inverseDiamondHecke Δ hg ((a⁻¹)⁻¹ • y)))) := by
    have hu' : P (A u) (B v) (c y) = c (b⁻¹ • inverseDiamondHecke Δ hg (a • y)) :=
      complexHeckePicardFor_translate N Δ ℓ ι α β hu hv y _
        (complexHeckePicardFor_forward N Δ ℓ hg ι _)
    rw [hu', complexHeckePicardFor_backward, inv_inv]
  have h₂ (y : Ja) : P α β (P (B v) (A u) (c y)) =
      c (inverseDiamondHecke Δ hg (a⁻¹ • (heckeOperatorHAlong ℚbar N Δ ℓ ((b⁻¹)⁻¹ • y)))) := by
    have hv' : P (B v) (A u) (c y) = c (a⁻¹ • heckeOperatorHAlong ℚbar N Δ ℓ (b • y)) :=
      complexHeckePicardFor_translate N Δ ℓ ι β α hv hu y _
        (complexHeckePicardFor_backward N Δ ℓ ι _)
    rw [hv', complexHeckePicardFor_forward N Δ ℓ hg, inv_inv]
  obtain ⟨x, hx, ht⟩ := projection_trace_integral N Δ ℓ ι p k β α (A u) (B v) f
    (fun t n => h₁ ((t : ℕ → Ja) n))
  obtain ⟨y, hy, ht'⟩ := projection_trace_integral N Δ ℓ ι p k α β (B v) (A u) g
    (fun t n => h₂ ((t : ℕ → Ja) n))
  refine ⟨x + y, ?_, ?_⟩
  · rw [Int.cast_add, hx, hy, intersectionDifferentialSum, Complex.add_re, mul_add]
  rw [Int.cast_add, ← ht, ← ht', mixedHeckeTrace, bareHeckeTate_eq_baseChange,
    standardHeckeTate_eq_baseChange]
  simp only [f, g, intermediateJacobianAutTate, LinearMap.baseChange_mul]
  congr 1
  · rw [mul_assoc, LinearMap.trace_mul_comm]
    simp only [mul_assoc]
  · rw [LinearMap.trace_mul_comm]
    simp only [mul_assoc]

#print axioms mixedHeckeTrace_eq_projection_traces

/-- The two differential traces are enough even without a sign condition on Δ. -/
theorem finiteHeckeIntersectionFormula_of_projection_traces
    (h : ∀ (u v : Aut), {x : X | ∃ Q, Q ∈ (pointDivisor N ℓ Δ hg x).support ∧
        v Q ∈ (pointDivisor N ℓ Δ hg (u x)).support}.Finite →
      (heckeIntersectionNumber N Δ ℓ hg u v : ℝ) +
        (intersectionDifferentialSum N Δ ℓ u v).re = 2 * ((ℓ : ℝ) + 1)^2) :
    FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι := by
  apply finiteHeckeIntersectionFormula_of_traceIdentity
  intro u v a b hu hv hfin
  obtain ⟨z, hz, ht⟩ := mixedHeckeTrace_eq_projection_traces N Δ ℓ hg ι p k hu hv
  have hr : (z : ℝ) + 2 * (heckeIntersectionNumber N Δ ℓ hg u v : ℝ) =
      4 * ((ℓ : ℝ) + 1)^2 := by
    rw [hz]
    linear_combination 2 * h u v hfin
  have hi : z + 2 * (heckeIntersectionNumber N Δ ℓ hg u v : ℤ) =
      4 * ((ℓ : ℤ) + 1)^2 := by exact_mod_cast hr
  dsimp only
  rw [ht]
  have hk := congrArg (Int.castRingHom k) hi
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    Int.coe_castRingHom] at hk
  exact hk

#print axioms finiteHeckeIntersectionFormula_of_projection_traces

#print axioms complexHeckePicardFor_forward
#print axioms complexHeckePicardFor_backward
#print axioms complexHeckePicardFor_translate

end
end Paper60.OggPort
