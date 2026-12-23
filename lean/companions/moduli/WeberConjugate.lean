import WeberSeparate
import WeberPointExists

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

variable {s : XH V.toAffine.Point N Δ}

/-- Conjugate the coefficients of the equation and both coordinates of
each point in the marking. -/
def conjugate (r : Gal) (s : XH V.toAffine.Point N Δ) :
    XH (V.map (r : Qbar →+* Qbar)).toAffine.Point N Δ := by
  refine ⟨ringPointMap V (r : Qbar →+* Qbar) '' s.val, ?_⟩
  obtain ⟨P,hP,he⟩ := s.property
  refine ⟨ringPointMap V (r : Qbar →+* Qbar) P, ?_, ?_⟩
  · rw [addOrderOf_injective _ (ringPointMap_injective _ _), hP]
  · rw [he, image_orb]

theorem change_j [V.IsElliptic] (e : Change (V.map ι.toRingHom) (curve z)) :
    (curve z).j = ι V.j := by
  have he {A B : WeierstrassCurve ℂ} [A.IsElliptic] [B.IsElliptic]
      (e : Change A B) : B.j = A.j := by
    obtain ⟨C, h, -⟩ := e
    subst A
    rw [variableChange_j]
  rw [he e, map_j]
  rfl

theorem point_isOver [V.IsElliptic] (p : Presentation ι V s z) (v : Pb)
    (hz : arithmeticPoint N ⊥ ι v = qb z) : IsOver N ⊥ V.j v := by
  obtain ⟨a,ha⟩ := isOver_of_point v hz
  have h := ι.injective ((change_j p.iso).symm.trans (on_j ha hz))
  rw [h]
  exact ha

/-- On X₁ the two corrected coordinates suffice, even when the underlying
curve has four or six automorphisms. The chosen marking may already have
been taken modulo a larger subgroup. -/
theorem full_galois [V.IsElliptic] (h : Compatible ι κ) (hN : 2 ≤ N)
    (p : Presentation ι V s z) (r : Gal) (v : Pb)
    (hv : arithmeticPoint N ⊥ ι v = qb z) {w : ℍ}
    (hw : arithmeticPoint N ⊥ ι (cyclotomicDiamondGalois N ⊥ κ r • v) = qb w) :
    Nonempty (Presentation ι (V.map (r : Qbar →+* Qbar)) (conjugate r s) w) := by
  have hj : (curve w).j = ι (V.map (r : Qbar →+* Qbar)).j := by
    rw [map_j]
    exact on_j (galois_isOver N ⊥ κ hN r (point_isOver p v hv)) hw
  obtain ⟨P,hP,hs,he⟩ := representative p
  let f : Qbar →+* Qbar := r
  let Q := ringPointMap V f P
  have hQ : addOrderOf Q = N := (addOrderOf_injective _ (ringPointMap_injective V f) P).trans hP
  refine presentation_of_powers hN Δ hj Q hQ ?_ ?_
  · change ringPointMap V f '' s.val = _
    rw [hs, image_orb]
  · intro d hd hn
    rw [den_map] at hn
    have h₀ : den d V ≠ 0 := (map_ne_zero_iff _ r.injective).mp hn
    obtain ⟨hm,hv'⟩ := power_eval hN h v hv p.iso P he d hd h₀
    obtain ⟨hm',hw'⟩ := power_eval_galois hN κ v r d hm
    have he' := on_value _ _ hw _ hm'
    have hw₀ : den d (curve w) ≠ 0 := by
      obtain ⟨e⟩ := Change.exists_of_j (U := (V.map f).map ι.toRingHom) (V := curve w)
        (by rw [map_j, hj]; rfl)
      intro hz'
      have hi := den_map d (V.map f) ι.toRingHom
      rw [← e.eq, den_change d hd, hz', mul_zero, den_map] at hi
      exact hn (ι.injective (hi.symm.trans (map_zero ι).symm))
    rw [power_value hN h w d hd hw₀,hw',hv'] at he'
    rw [show Q = ringPointMap V f P from rfl, power_map]
    exact (OnePoint.coe_injective he').symm

end Paper60.Weber
