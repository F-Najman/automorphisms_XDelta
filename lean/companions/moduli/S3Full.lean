import S3End
import S5Scheme
import CheckConductorDescent

/-! Recover the full Jacobian relation, with the native weighted Hecke map. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
open CategoryTheory AlgebraicGeometry NeronModelInfra
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel ↥(xHFunctionFieldBar N Δ)
local notation "D" => arithmeticDiamond N Δ

open Paper60.Hecke Paper60.GonalityBridge GoodReductionJacobian
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
local notation "XΔ" => Analytic.Curve (gammaDelta N Δ)
local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
local notation "T" => markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)

include hs in
theorem marked_on_arithmetic (ι : Qbar →ₐ[ℚ] ℂ) (x₀ : XΔ) (x : J) :
    T (analyticArithmeticPicard N Δ ι x₀ x) =
      analyticArithmeticPicard N Δ ι x₀ (heckeOperatorHAlong Qbar N Δ ℓ x) := by
  erw [markedAnalyticHeckePicard, AddMonoidHom.comp_apply,
    analyticHecke_on_arithmetic N Δ ℓ hg hs, analyticDiamond_on_arithmetic N Δ _
      _ (goodPrimeDiamondRepresentative_label N ℓ hg)]
  unfold inverseDiamondHecke
  rw [AddMonoidHom.comp_apply, ← diamondHBar_mul, mul_inv_cancel,
    diamondHBar_apply, (diamondAutHBar_mul_and_diamondAutHBar_one N Δ).2, map_one, one_smul]

variable (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
local notation "c" => cyclotomicDiamondConj N Δ κ

include hs in
theorem picard35 (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 <
    Analytic.genus (gammaDelta N Δ)) (a : Ga) (s : Gal)
    (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg) (x : J) :
    heckeOperatorHAlong Qbar N Δ ℓ (move a x) = move (c s a) (heckeOperatorHAlong Qbar N Δ ℓ x) := by
  let ι : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let x₀ : XΔ := ofCusp ((gammaDelta N Δ).cuspOrbitOfSL2Z 1)
  obtain ⟨u,v,hu,hv,he⟩ := markedAnalyticHeckePicard_proposition35 Δ κ hcm ℓ hg hs ι s hsℓ a
  have h := DFunLike.congr_fun he (analyticArithmeticPicard N Δ ι x₀ x)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    analyticAutPicard_on_arithmetic N Δ ι x₀ u a hu] at h
  erw [marked_on_arithmetic ℓ hg hs,
    marked_on_arithmetic ℓ hg hs, analyticAutPicard_on_arithmetic N Δ ι x₀ v _ hv] at h
  exact analyticArithmeticPicard_injective N Δ ι x₀ h

variable (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ)
    (C : Factor I.fourier A.op) (g : ℕ) [SmoothOfRelativeDimension g C.b]
    (hcm : 2 * g < Analytic.genus (gammaDelta N Δ) - 1)

include A C hcm in
theorem bound : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 <
    Analytic.genus (gammaDelta N Δ) := by
  have := geometric_dimension Δ C.law (C.realization A.image_eq) C.comm C.abelian g
  omega

include A C hcm hs in
/-- Proposition 3.5 on the entire geometric Jacobian. Composition is
written left to right. The CM bound uses the dimension of its CM factor. -/
theorem proposition35 (a : Ga) (s : Gal)
    (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg) :
    compPt (hom I (aut a)) (hom I (hecke ℓ)) =
    compPt (hom I (hecke ℓ)) (hom I (aut (c s a))) := by
  apply hom_ext I
  intro x
  rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, hom_pts, hom_pts, hom_pts, hom_pts]
  exact congrArg I.pts (picard35 ℓ hg hs κ (bound I A C g hcm) a s hsℓ x)

#print axioms proposition35

local notation "Div0" => (Divisor.degZero (K := Qbar) (F := Fa))

theorem hecke_divisor (d : Div0) :
    ∃ e : Div0, e.val = Weighted.native N ℓ Δ d.val ∧
      heckeOperatorHAlong Qbar N Δ ℓ (Pic0.mk d) = Pic0.mk e := by
  obtain ⟨h0, ha, hb, hP, hfin, hFI, hn⟩ := heckeInputsHAlong Qbar N Δ ℓ
  let _ := hP
  rw [heckeOperatorHAlong_eq h0 ha hb hFI hfin hn, heckePic0HBar, Pic0.correspondence_mk]
  refine ⟨_, ?_, rfl⟩
  rw [Pic0.coe_degZeroCorrespondence]
  rfl
#print axioms hecke_divisor
end
end Paper60.SectionThree

