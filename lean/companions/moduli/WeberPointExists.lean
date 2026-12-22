import WeberPowers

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

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra Paper60.Descent Paper60.Weighted
open OnePoint
open scoped Real OnePoint

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "F₀" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry)
open private exists_complexFourierPlaceLift_of_notMem from CheckPicardCoefficientExtension

/-- Each complex point over an algebraic j is itself algebraic. -/
theorem point_exists {z : ℍ} {a : Qbar} (hj : (curve z).j = ι a) :
    ∃ P : Pa, arithmeticPoint N Δ ι P = qG z := by
  let f := arithmeticJ N Δ - algebraMap Qbar Fa a
  let g := fourierMeromorphic N Δ ι f
  have hn : g ≠ 0 := (map_ne_zero_iff _ (fourierMeromorphic N Δ ι).injective).mpr
    (sub_ne_zero.mpr (RationalCurve.j_ne_constant a))
  have hg : g (qG z) = ((0 : ℂ) : OnePoint ℂ) := by
    have hJ : fourierMeromorphic N Δ ι (arithmeticJ N Δ) (qG z) = (ι a : OnePoint ℂ) := by
      change (analyticFourierEquiv N Δ).symm
        (complexFourierEmbedding ι F₀ (arithmeticJ N Δ)) (qG z) = _
      rw [arithmeticJ_complex, AlgEquiv.symm_apply_apply, analyticJ,
        compactifiedQuotientComap_apply, TauCeti.ModularGroup.coe_jMeromorphicFunction,
        compactifiedQuotientMap_ofQuotient, TauCeti.ModularGroup.jSphere_ofQuotient, ← hj, curve_j]
      rfl
    unfold g f
    rw [map_sub, MeromorphicFunction.sub_apply_of_eq_coe hJ (on_constant (ι := ι) a _), sub_self]
  have hi : g⁻¹ (qG z) = ∞ := by
    by_contra hp
    have h := MeromorphicFunction.mul_apply_of_eq_coe hg (MeromorphicFunction.coe_finitePart hp).symm
    rw [mul_inv_cancel₀ hn, MeromorphicFunction.coe_one, zero_mul] at h
    exact one_ne_zero (OnePoint.coe_injective h)
  let e := analyticFourierEquiv N Δ
  let v := analyticToNativePlaceEquiv e (qG z)
  have he : complexFourierEmbedding ι F₀ f⁻¹ ∉ v.toValuationSubring := by
    change _ ∉ (TauCeti.Place.map e (MeromorphicFunction.place (qG z))).integers
    rw [TauCeti.Place.mem_integers_map_iff, MeromorphicFunction.mem_integers_place_iff,
      not_not, map_inv₀, map_inv₀]
    exact hi
  obtain ⟨P,hP⟩ := exists_complexFourierPlaceLift_of_notMem ι F₀
    (intermediateFourierFieldGenerators N Δ) v ⟨f⁻¹, he⟩
  refine ⟨P, (analyticToNativePlaceEquiv e).injective ?_⟩
  exact (arithmeticPoint_spec N Δ ι P).trans hP.symm

end Paper60.Weber
