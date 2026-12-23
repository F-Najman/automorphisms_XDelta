import WeberIso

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

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

abbrev fibre (a : Qbar) := (fibreCurve a).baseChange Qbar

abbrev scalar (ι : Qbar →ₐ[ℚ] ℂ) (V : WeierstrassCurve Qbar) :=
  ringPointMap V ι.toRingHom

/-- Identification of an arithmetic pair with the analytic pair by an actual
change of Weierstrass coordinates after extending scalars. -/
structure Presentation (ι : Qbar →ₐ[ℚ] ℂ) (V : WeierstrassCurve Qbar)
    (s : XH V.toAffine.Point N Δ) (z : ℍ) where
  iso : Change (V.map ι.toRingHom) (curve z)
  marked : iso.e '' (scalar ι V '' s.val) = (marking Δ z).val

theorem fibre_j (a : Qbar) : (fibre a).j = a := by
  change ((ofJ a).map (RingHom.id Qbar)).j = _
  rw [map_j, ofJ_j]
  rfl

theorem presentation_of_poly (hN : 2 ≤ N) {a : Qbar} (h₀ : a ≠ 0) (h₁ : a ≠ 1728)
    {z : ℍ} (hj : (curve z).j = ι a) (s : Marking N Δ a)
    (hp : (markingPoly N Δ s).map ι.toRingHom =
      orbitPolyW N Δ (curve z) (point z (1 / (N : ℂ)))) :
    Nonempty (Presentation ι (fibre a) s z) := by
  obtain ⟨e⟩ := Change.exists_of_j (U := (fibre a).map ι.toRingHom) (V := curve z)
    (by rw [map_j, fibre_j, hj]; rfl)
  obtain ⟨P, hP, hs⟩ := s.property
  have he : s = ⟨orb Δ P, P, hP, rfl⟩ := Subtype.ext hs
  rw [he, markingPoly_mk N Δ P hP, orbitPoly_eq_orbitPolyW, orbitPolyW_ringPointMap] at hp
  let Q := scalar ι (fibre a) P
  have hQ : addOrderOf Q = N :=
    (addOrderOf_injective _ (ringPointMap_injective _ _) P).trans hP
  obtain ⟨h₄, h₆⟩ := fibreCurve_c₄_c₆_ne_zero h₀ h₁
  have hmem : orb Δ Q = orb Δ (e.e.symm (point z (1 / (N : ℂ)))) := by
    refine separate hN ((fibre a).map ι.toRingHom) ?_ ?_ hQ
      ((e.e.symm.addOrderOf_eq _).trans (point_order z N)) ?_
    · rw [map_c₄]
      exact (map_ne_zero_iff _ ι.injective).mpr h₄
    · rw [map_c₆]
      exact (map_ne_zero_iff _ ι.injective).mpr h₆
    · rw [← e.orbit (Δ := Δ) (e.e.symm _), e.e.apply_symm_apply]
      exact hp
  refine ⟨e, ?_⟩
  change e.e.toAddMonoidHom '' (scalar ι (fibre a) '' s.val) = _
  rw [hs, image_orb, hmem, image_orb, AddEquiv.coe_toAddMonoidHom, e.e.apply_symm_apply]
  rfl

theorem presentation_of_specializes (h : Compatible ι κ) (hN : 2 ≤ N)
    {a : Qbar} (h₀ : a ≠ 0) (h₁ : a ≠ 1728)
    {P : Pa} (ha : IsOver N Δ a P) {z : ℍ} (hz : arithmeticPoint N Δ ι P = qG z)
    (s : Marking N Δ a) (hs : Specializes N Δ (orbitCoeff N Δ κ hN) P s) :
    Nonempty (Presentation ι (fibre a) s z) :=
  presentation_of_poly hN h₀ h₁ (on_j ha hz) s (marking_polynomial h hN h₁ ha hz s hs)

/-- For an ordinary geometric point of the descended curve the arithmetic
and complex constructions give isomorphic marked elliptic curves. -/
theorem ordinary_presentation (h : Compatible ι κ) (hN : 2 ≤ N)
    (R : RationalCurve N Δ κ) {a : Qbar} (h₀ : a ≠ 0) (h₁ : a ≠ 1728)
    (x : {x : SchemeHomOver base R.model.toBase // R.HasJ x a})
    {z : ℍ} (hz : realize ι R x.val = qG z) :
    Nonempty (Presentation ι (fibre a) (R.ordinary hN h₀ h₁ x) z) :=
  presentation_of_specializes h hN h₀ h₁ ((R.finiteFibre a).symm x).property hz _
    (R.ordinary_spec hN h₀ h₁ x)

end Paper60.Weber
