import WeberPowerValue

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

local notation "X" => Analytic.Curve ΓΔ

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "Γb" => gammaDelta N ⊥
local notation "Gb" => Analytic.projectiveGroup Γb

local notation "qb" => (fun τ : ℍ => ofQuotient (Γ := Gb) (Quotient.mk'' τ))

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

local notation "Fb" => xHFunctionFieldBar N ⊥
local notation "Pb" => Place Qbar Fb
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable (hN : 2 ≤ N) {V : WeierstrassCurve Qbar} {z : ℍ}

theorem power_eval (h : Compatible ι κ) (v : Pb) (hz : arithmeticPoint N ⊥ ι v = qb z)
    (e : Change (V.map ι.toRingHom) (curve z)) (P : V.toAffine.Point)
    (he : e.e (scalar ι V P) = point z (1 / (N : ℂ)))
    (d : ℕ) (hd : d = 2 ∨ d = 3) (hdv : den d V ≠ 0) :
    corrected κ hN d ∈ v.toValuationSubring ∧
      v.evalAt (corrected κ hN d) = powerVal d V P := by
  have hn : den d (curve z) ≠ 0 := by
    intro hn
    have hh := den_map d V ι.toRingHom
    rw [← e.eq, den_change d hd, hn, mul_zero] at hh
    exact hdv (ι.injective (hh.symm.trans (map_zero ι).symm))
  have hv := power_value hN h z d hd hn
  rw [← he, e.formula, power_change d hd, scalar, power_map] at hv
  have hm := ((arithmeticPoint_iff N ⊥ ι _ _).mp hz (corrected κ hN d)).mpr
    (by rw [hv]; exact OnePoint.coe_ne_infty _)
  exact ⟨hm, ι.injective (OnePoint.coe_injective ((on_value v _ hz _ hm).symm.trans hv))⟩

/-- At every finite point the defined coordinates transform as ordinary
algebraic numbers under the twisted arithmetic action. -/
theorem power_eval_galois (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
    (v : Pb) (r : Gal) (d : ℕ) (hm : corrected κ hN d ∈ v.toValuationSubring) :
    corrected κ hN d ∈ (cyclotomicDiamondGalois N ⊥ κ r • v).toValuationSubring ∧
    (cyclotomicDiamondGalois N ⊥ κ r • v).evalAt (corrected κ hN d) =
      r (v.evalAt (corrected κ hN d)) := by
  obtain ⟨x,hx,hfin⟩ := (intermediateFourierFieldGenerators N ⊥).1
  let : IsCurveOver Qbar Fb := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hr := (Place.isRational_iff_deg_eq_one v).mpr
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have he := evalAt_semilinear_smul (cyclotomicDiamondGalois N ⊥ κ r) v hr hm
  rwa [baseAut_cyclotomicDiamondGalois, cdg_smul_of_mem N ⊥ κ r (corrected_fixed κ hN d)] at he

theorem change_realize (e : Change (V.map ι.toRingHom) (curve z)) :
    ∃ P : V.toAffine.Point, addOrderOf P = N ∧
      e.e (scalar ι V P) = point z (1 / (N : ℂ)) := by
  have hi : V.IsElliptic := by
    have hu : (V.map ι.toRingHom).IsElliptic := by rw [← e.eq]; infer_instance
    rw [isElliptic_iff, isUnit_iff_ne_zero] at hu ⊢
    rw [map_Δ] at hu
    exact (map_ne_zero_iff _ ι.injective).mp hu
  let Q := e.e.symm (point z (1 / (N : ℂ)))
  have ho : addOrderOf Q = N := (e.e.symm.addOrderOf_eq _).trans (point_order z N)
  obtain ⟨P,hP⟩ := scalar_torsion ι V N Q (nsmul_of_addOrderOf_eq ho)
  refine ⟨P, ?_, (congrArg e.e hP).trans (e.e.apply_symm_apply _)⟩
  rw [← addOrderOf_injective _ (ringPointMap_injective V ι.toRingHom) P]
  exact (congrArg addOrderOf hP).trans ho

theorem representative {s : XH V.toAffine.Point N Δ} (p : Presentation ι V s z) :
    ∃ P : V.toAffine.Point, addOrderOf P = N ∧ s.val = orb Δ P ∧
      p.iso.e (scalar ι V P) = point z (1 / (N : ℂ)) := by
  obtain ⟨P, hP, he⟩ := change_realize (N := N) p.iso
  refine ⟨P, hP, ?_, he⟩
  apply Set.image_injective.mpr (ringPointMap_injective V ι.toRingHom)
  apply Set.image_injective.mpr p.iso.e.injective
  change p.iso.e.toAddMonoidHom '' (scalar ι V '' s.val) =
    p.iso.e.toAddMonoidHom '' (scalar ι V '' orb Δ P)
  rw [show p.iso.e.toAddMonoidHom '' (scalar ι V '' s.val) = _ from p.marked,
    image_orb, image_orb, AddEquiv.coe_toAddMonoidHom, he]
  rfl

end Paper60.Weber
