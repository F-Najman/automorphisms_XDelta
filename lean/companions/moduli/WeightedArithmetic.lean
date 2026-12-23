import WeightedOrbit
import CheckArithmeticCuspsRational
import MarkedValues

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

namespace Paper60.Weighted

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open private hasPrincipalDivisors_base from CheckHeckeTranspose

local notation "Qbar" => AlgebraicClosure ℚ

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "X" => Analytic.Curve ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "F₀" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ft" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false
local notation "input" => (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The arithmetic Hecke correspondence has the native FLT order of the two legs. -/
def native (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (Δ : Subgroup (ZMod N)ˣ) :
    AlgebraicCurve.Divisor Qbar (xHFunctionFieldBar N Δ) →+ AlgebraicCurve.Divisor Qbar (xHFunctionFieldBar N Δ) :=
  have h := (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out
  have := h.snd.snd.snd.fst
  heckeDivHBar h.snd.fst h.snd.snd.fst

private theorem swap (hg : ¬ ℓ ∣ N) (A : AlgebraicCurve.Divisor Qbar Fa) :
    letI := (input).snd.snd.snd.fst
    native N ℓ Δ A =
      SemilinearAut.ofAlgAut (arithmeticDiamond N Δ (primeDiamond hg)) •
        heckeDivHBarTranspose (input).snd.fst (input).snd.snd.fst A := by
  have := (input).snd.snd.snd.fst
  have := hasPrincipalDivisors_base Δ
  let α : ↥(Fa) →ₐ[Qbar] laurentBaseChange Qbar Ft := heckeAlphaHBar Qbar N Δ ℓ
  let β : ↥(Fa) →ₐ[Qbar] laurentBaseChange Qbar Ft := heckeBetaHBar Qbar N Δ ℓ
  let δ := diamondAutHBar N Δ (primeDiamond hg)
  obtain ⟨w, hwα, hwβ⟩ :=
    exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar N Δ hg (heckeDiamondInputsHAll N Δ)
  have he := Divisor.ofAlgAut_smul_correspondence_eq_correspondence_ofAlgAut_smul_of_comp_eq_comp
    α β (input).snd.fst (input).snd.snd.fst w δ 1 (AlgHom.ext hwβ)
      (AlgHom.ext fun x => hwα x) A
  simp only [map_one, one_smul] at he
  exact he.symm

variable (ι : Qbar →ₐ[ℚ] ℂ)

private theorem native_lift (A : AlgebraicCurve.Divisor Qbar Fa) :
    (A.mapDomain (arithmeticPoint N Δ ι)).mapDomain
      (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)) =
      complexFourierDivisorConorm ι F₀ (intermediateFourierFieldGenerators N Δ) A := by
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun f => A.mapDomain f) (funext (arithmeticPoint_spec N Δ ι))

private theorem transpose (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (P : Pa) (z : ℍ) (hz : arithmeticPoint N Δ ι P = qG z) :
    letI := (input).snd.snd.snd.fst
    (heckeDivHBarTranspose (input).snd.fst (input).snd.snd.fst (Finsupp.single P 1)).mapDomain
      (arithmeticPoint N Δ ι) = pointDivisor N ℓ Δ hg (qG z) := by
  have := (input).snd.snd.snd.fst
  have := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let α := heckeAlphaHBar ℂ N Δ ℓ
  let β := heckeBetaHBar ℂ N Δ ℓ
  have ha := complexHecke_isIntegral N Δ ℓ α
  have hb := complexHecke_isIntegral N Δ ℓ β
  let H := CohCarrier.GammaH N Δ
  let H' := H ⊓ Gamma0 (N * ℓ)
  have ht := translation_mem_GammaH N Δ
  have ht' : ModularGroup.T ∈ H' := ⟨ht, mem_Gamma0_iff_dvd.mpr (dvd_zero _)⟩
  obtain ⟨B⟩ := ModularCurve.exists_complexPlaceDictionaryOf H ht F₀ rfl
  obtain ⟨B'⟩ := ModularCurve.exists_complexPlaceDictionaryOf H' ht' Ft rfl
  let e := analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
  have he := heckePointDivisor_eq_transpose_on_interior hg hs B B'
    (complexHecke_betaDefined N Δ ℓ) ha hb e (analyticFourierPlace_eq N Δ B) z
  apply Finsupp.mapDomain_injective e.injective
  refine (native_lift ι _).trans (Eq.trans ?_ he.symm)
  have hc := complexFourierDivisorConorm_correspondence ι F₀
    (intermediateFourierFieldGenerators N Δ) (heckeTopFourierFieldGenerators N Δ ℓ)
    (input).snd.fst ha (input).snd.snd.fst hb (complexFourierEmbedding_heckeAlpha ι N Δ ℓ)
    (complexFourierEmbedding_heckeBeta ι N Δ ℓ) (Finsupp.single P 1)
  apply hc.trans
  rw [← native_lift, Finsupp.mapDomain_single, hz, Finsupp.mapDomain_single,
    analyticFourierPlace_eq N Δ B]
  rfl

/-- After the positive diamond adjustment the paper's divisor is the native
arithmetic operator itself. This is equality on divisors before passage to Picard groups. -/
theorem native_analytic (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (P : Pa) (z : ℍ) (hz : arithmeticPoint N Δ ι P = qG z) :
    (native N ℓ Δ (Finsupp.single P 1)).mapDomain (arithmeticPoint N Δ ι) =
      markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z) := by
  have := (input).snd.snd.snd.fst
  rw [swap hg, SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp,
    markedAnalyticHeckePointDivisor, ← transpose ι hg hs P z hz]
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

end Paper60.Weighted
