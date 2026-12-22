import P41Compact
import Paper60Sections

/-! The two degeneracy maps on compact surfaces give the full arithmetic
Hecke divisor. This comparison also treats the points over infinity. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Criterion

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open Paper60.Weighted Paper60.OggPort.Cauchy Paper60.OneCorrespondence
open private swap native_lift from WeightedArithmetic

local notation "Qbar" => AlgebraicClosure ℚ

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ


local notation "X" => Analytic.Curve ΓΔ


local notation "F₀" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ft" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false
local notation "input" => (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ι : Qbar →ₐ[ℚ] ℂ)
local notation "ap" => arithmeticPoint N Δ ι

theorem complex_correspondence (hg : ¬ ℓ ∣ N) (x : X) :
    letI := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
    let E := analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
    let α := heckeAlphaHBar ℂ N Δ ℓ
    let β := heckeBetaHBar ℂ N Δ ℓ
    (pointDivisor N ℓ Δ hg x).mapDomain E =
      Divisor.correspondence α β (complexHecke_isIntegral N Δ ℓ α)
        (complexHecke_isIntegral N Δ ℓ β) (Finsupp.single (E x) 1) := by
  have := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let α := heckeAlphaHBar ℂ N Δ ℓ
  let β := heckeBetaHBar ℂ N Δ ℓ
  let a := firstProjection N ℓ Δ
  let b := secondProjection N ℓ Δ hg
  let e := analyticFourierEquiv N Δ
  obtain ⟨d,hd⟩ := exists_heckeSource_field N Δ ℓ hg
  have ha := analytic_leg N Δ ℓ hg d hd α a a.holomorphic a.nonconstant
    (heckeSourcePoint_first N Δ ℓ hg)
  have hb := analytic_leg N Δ ℓ hg d hd β b b.holomorphic b.nonconstant
    (heckeSourcePoint_second N Δ ℓ hg)
  dsimp only [pointDivisor, correspondencePointDivisor]
  rw [compact_pushforward e d b β (complexHecke_isIntegral N Δ ℓ β) hb,
    compact_pullback e d a α (complexHecke_isIntegral N Δ ℓ α) ha]
  change Divisor.pushforwardAlong β _ (Divisor.pullbackAlong α _
    (Finsupp.mapDomain _ (Finsupp.single x (1 : ℤ)))) = _
  rw [Finsupp.mapDomain_single]
  rfl

private theorem transpose_all (hg : ¬ ℓ ∣ N)
    (P : Pa) :
    letI := (input).snd.snd.snd.fst
    (heckeDivHBarTranspose (input).snd.fst (input).snd.snd.fst (Finsupp.single P 1)).mapDomain
      (arithmeticPoint N Δ ι) = pointDivisor N ℓ Δ hg (ap P) := by
  have := (input).snd.snd.snd.fst
  have := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let α := heckeAlphaHBar ℂ N Δ ℓ
  let β := heckeBetaHBar ℂ N Δ ℓ
  have ha := complexHecke_isIntegral N Δ ℓ α
  have hb := complexHecke_isIntegral N Δ ℓ β
  let e := analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
  apply Finsupp.mapDomain_injective e.injective
  refine (native_lift ι _).trans (Eq.trans ?_ (complex_correspondence hg (ap P)).symm)
  have hc := complexFourierDivisorConorm_correspondence ι F₀
    (intermediateFourierFieldGenerators N Δ) (heckeTopFourierFieldGenerators N Δ ℓ)
    (input).snd.fst ha (input).snd.snd.fst hb (complexFourierEmbedding_heckeAlpha ι N Δ ℓ)
    (complexFourierEmbedding_heckeBeta ι N Δ ℓ) (Finsupp.single P 1)
  apply hc.trans
  rw [← native_lift, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

/-- After the positive diamond adjustment the paper's divisor is the native
arithmetic operator itself. This is equality on divisors before passage to Picard groups. -/
theorem native_analytic_all (hg : ¬ ℓ ∣ N)
    (P : Pa) :
    (native N ℓ Δ (Finsupp.single P 1)).mapDomain (arithmeticPoint N Δ ι) =
      markedAnalyticHeckePointDivisor N Δ ℓ hg (ap P) := by
  have := (input).snd.snd.snd.fst
  rw [swap hg, SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp,
    markedAnalyticHeckePointDivisor, ← transpose_all ι hg P]
  let γ := goodPrimeDiamondRepresentative N ℓ hg
  have hγ := goodPrimeDiamondRepresentative_label N ℓ hg
  have hpt : (arithmeticPoint N Δ ι) ∘
      (fun p : Pa => SemilinearAut.ofAlgAut (arithmeticDiamond N Δ (primeDiamond hg)) • p) =
      (analyticDiamond N Δ γ) ∘ arithmeticPoint N Δ ι := by
    funext p
    rw [← hγ]
    exact arithmeticPoint_diamond N Δ ι γ p
  rw [hpt, Finsupp.mapDomain_comp]
  rfl

local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)

/-- Descend the marked analytic identity for one specified lift to the full
divisor equality on arithmetic places. -/
theorem step_of_marked (hg : ¬ ℓ ∣ N) {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
    {σ : Qbar ≃ₐ[ℚ] Qbar} {u : Analytic.Aut ΓΔ} {a : Ga}
    (hu : AnalyticAutDescends N Δ ι u a) (h : MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a) :
    Step ℓ κ σ a := by
  obtain ⟨v, hv, he⟩ := h
  intro P
  have ev : ap ∘ (fun Q : Pa => push (cyclotomicDiamondConj N Δ κ σ a) • Q) =
      (v : X → X) ∘ ap := funext (point_push ι hv)
  apply Finsupp.mapDomain_injective (arithmeticPoint_injective N Δ ι)
  rw [native_analytic_all ι hg, point_push ι hu, he, SemilinearAut.divisor_smul_def,
    ← Finsupp.mapDomain_comp, ev, Finsupp.mapDomain_comp, native_analytic_all ι hg]
  rfl

end Paper60.Criterion
