import WeberFourier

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

open private complexFourierEmbedding_constants from CheckPicardCoefficientExtension

open P2MW.S_AlgebraicCurve_CurveModel_eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange.ChartValueUnique

theorem on_constant (a : Qbar) (x : X) :
    fourierMeromorphic N Δ ι (algebraMap Qbar Fa a) x = (ι a : OnePoint ℂ) := by
  change (analyticFourierEquiv N Δ).symm
    (complexFourierEmbedding ι F₀ (algebraMap Qbar Fa a)) x = _
  rw [complexFourierEmbedding_constants, AlgEquiv.commutes, MeromorphicFunction.coe_algebraMap]

theorem on_residue (P : Pa) (x : X) (hx : arithmeticPoint N Δ ι P = x)
    (f : Fa) (a : Qbar) (ha : f - algebraMap Qbar Fa a ∈ P.toValuationSubring.nonunits) :
    fourierMeromorphic N Δ ι f x = (ι a : OnePoint ℂ) := by
  have hm := (arithmeticPoint_iff N Δ ι P x).mp hx
  have hf : f ∈ P.toValuationSubring := by
    simpa only [sub_add_cancel] using add_mem
      (mem_of_mem_nonunits P.toValuationSubring ha) (P.algebraMap_mem' a)
  have he := (MeromorphicFunction.coe_finitePart ((hm f).mp hf)).symm
  rw [he]
  apply congrArg OnePoint.some
  by_contra hn
  rw [ValuationSubring.mem_nonunits_iff_or] at ha
  rcases ha with hz | hinv
  · have h := he.symm.trans (by rw [sub_eq_zero.mp hz, on_constant])
    exact hn (OnePoint.coe_injective h)
  · apply hinv
    rw [hm, map_inv₀, map_sub, MeromorphicFunction.inv_apply_of_eq_coe
      (MeromorphicFunction.sub_apply_of_eq_coe he (on_constant (ι := ι) a x)) (sub_ne_zero.mpr hn)]
    exact OnePoint.coe_ne_infty _

theorem eval_residue (P : Pa) (f : Fa) (hf : f ∈ P.toValuationSubring) :
    f - algebraMap Qbar Fa (P.evalAt f) ∈ P.toValuationSubring.nonunits := by
  obtain ⟨x,hx,hfin⟩ := (intermediateFourierFieldGenerators N Δ).1
  let : IsCurveOver Qbar Fa := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hr := (Place.isRational_iff_deg_eq_one P).mpr
    (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  let g : P.toValuationSubring := ⟨f, hf⟩
  change ((g - algebraMap Qbar P.toValuationSubring (P.evalAt f) :
      P.toValuationSubring) : Fa) ∈ P.toValuationSubring.nonunits
  rw [ValuationSubring.coe_mem_nonunits_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub,
    sub_eq_zero]
  exact (P.algebraMap_evalAt hr hf).symm

/-- The arithmetic evaluation of a regular function agrees with the actual
complex value after the prescribed embedding of the constants. -/
theorem on_value (P : Pa) (x : X) (hx : arithmeticPoint N Δ ι P = x)
    (f : Fa) (hf : f ∈ P.toValuationSubring) :
    fourierMeromorphic N Δ ι f x = (ι (P.evalAt f) : OnePoint ℂ) :=
  on_residue P x hx f _ (eval_residue P f hf)

attribute [local instance] curve_elliptic

/-- Agreement of the j-invariants on all finite fibres. -/
theorem on_j {P : Pa} {a : Qbar} (ha : IsOver N Δ a P)
    {z : ℍ} (hz : arithmeticPoint N Δ ι P = qG z) :
    (curve z).j = ι a := by
  have hn := sub_ne_zero.mpr (RationalCurve.j_ne_constant (N := N) (Δ := Δ) a)
  have h : arithmeticJ N Δ - algebraMap Qbar Fa a ∈ P.toValuationSubring.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or, or_iff_right hn,
      P.mem_iff_ord_nonneg (inv_ne_zero hn), P.ord_inv, not_le, neg_lt_zero]
    rw [IsOver, RationalCurve.jBar_eq] at ha
    exact ha
  have he := on_residue P _ hz _ a h
  change (analyticFourierEquiv N Δ).symm
    (complexFourierEmbedding ι F₀ (arithmeticJ N Δ)) (qG z) = _ at he
  rw [arithmeticJ_complex, AlgEquiv.symm_apply_apply, analyticJ,
    compactifiedQuotientComap_apply, TauCeti.ModularGroup.coe_jMeromorphicFunction,
    compactifiedQuotientMap_ofQuotient, TauCeti.ModularGroup.jSphere_ofQuotient] at he
  rw [curve_j]
  exact OnePoint.coe_injective he

end Paper60.Weber
