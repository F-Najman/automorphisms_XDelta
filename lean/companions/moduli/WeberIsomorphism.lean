import WeberTransform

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

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

variable {V U : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ} {t : XH U.toAffine.Point N Δ}
  {z w : ℍ}

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

/-- A marked isomorphism over the algebraic closure, rational in both directions. -/
structure BarIso (s : XH V.toAffine.Point N Δ) (t : XH U.toAffine.Point N Δ) where
  e : V.toAffine.Point ≃+ U.toAffine.Point
  forward : e.toAddMonoidHom ∈ rationalHomSet Qbar V U
  backward : e.symm.toAddMonoidHom ∈ rationalHomSet Qbar U V
  marked : e '' s.val = t.val

theorem inverse_rational (e : MarkedIso Δ z w) :
    Rational (z := w) (w := z) e.equiv.symm.toLinearMap.toAddMonoidHom := by
  obtain ⟨a,ha⟩ := scalar_of_rational e.rational
  have hn := scalar_ne (f := e.equiv.toLinearMap.toAddMonoidHom) e.equiv.surjective ha
  apply rational_of_scalar _ a⁻¹
  intro x
  apply e.equiv.injective
  change e.equiv (e.equiv.symm _) = e.equiv.toLinearMap.toAddMonoidHom _
  rw [e.equiv.apply_symm_apply, ha, mul_inv_cancel_left₀ hn]

namespace Presentation
variable [V.IsElliptic] [U.IsElliptic] (p : Presentation ι V s z) (q : Presentation ι U t w)
include p q

theorem descend_iso_exact (e : MarkedIso Δ z w) :
    ∃ a : BarIso s t, ∀ P, e.equiv (p.embed P) = q.embed (a.e P) := by
  obtain ⟨a,ha,he⟩ := p.descend_map q _ e.rational
  obtain ⟨b,hb,hf⟩ := q.descend_map p _ (inverse_rational e)
  have he' (P : V.toAffine.Point) : e.equiv (p.embed P) = q.embed (a P) := he P
  have hf' (Q : U.toAffine.Point) : e.equiv.symm (q.embed Q) = p.embed (b Q) := hf Q
  let i : V.toAffine.Point ≃+ U.toAffine.Point :=
    { toFun := a, invFun := b
      left_inv := fun P => p.injective (by rw [← hf', ← he', e.equiv.symm_apply_apply])
      right_inv := fun Q => q.injective (by rw [← he', ← hf', e.equiv.apply_symm_apply])
      map_add' := a.map_add }
  exact ⟨⟨i,ha,hb,(p.marks_iff q he).mp e.marked⟩,he'⟩

theorem extend_iso_exact (e : BarIso s t) :
    ∃ a : MarkedIso Δ z w, ∀ P, a.equiv (p.embed P) = q.embed (e.e P) := by
  obtain ⟨b,hb,h⟩ := p.lift_map q _ e.forward
  have hi (P : V.toAffine.Point) : b (p.embed P) = 0 ↔ P = 0 := by
    rw [h, map_eq_zero_iff _ q.injective]
    exact map_eq_zero_iff _ e.e.injective
  have hn : b ≠ 0 := by
    intro hz
    have ht := point_order z 2
    obtain ⟨Q,hQ⟩ := p.torsion 2 _ (nsmul_of_addOrderOf_eq ht)
    have h₀ := (hi Q).mp (by rw [hz]; rfl)
    rw [h₀,map_zero] at hQ
    rw [← hQ, addOrderOf_zero] at ht
    contradiction
  have hbi : Function.Injective b := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P hP
    have := finite_kernel (A := curve z) (B := curve w) hb hn
    let P' : b.ker := ⟨P,hP⟩
    let n := Nat.card b.ker
    have : NeZero n := ⟨Nat.card_pos.ne'⟩
    have ht : n • P = 0 := congrArg Subtype.val
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard P'))
    obtain ⟨Q,rfl⟩ := p.torsion n P ht
    rw [(hi Q).mp hP, map_zero]
  let i := LinearEquiv.ofBijective b.toIntLinearMap
    ⟨hbi, surjective_of_mem_rationalHomSet ℂ hb hn⟩
  exact ⟨⟨i,hb,(p.marks_iff q h).mpr e.marked⟩, h⟩

end Presentation

theorem eq_iff_iso [V.IsElliptic] [U.IsElliptic] (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {x y : Pt} (hx : Represents R ι x s) (hy : Represents R ι y t) :
    x = y ↔ Nonempty (BarIso s t) := by
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  obtain ⟨w,hw,⟨q⟩⟩ := hy
  rw [← (realize_injective ι R).eq_iff,hz,hw,eq_iff_markedIso hs]
  exact ⟨fun ⟨e⟩ => (p.descend_iso_exact q e).nonempty, fun ⟨e⟩ => (p.extend_iso_exact q e).nonempty⟩

theorem represents_unique [V.IsElliptic] (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ)
    (s : XH V.toAffine.Point N Δ) :
    ∃! x : Pt, Represents R ι x s := by
  obtain ⟨x,hx⟩ := represents_surjective s R ι
  exact ⟨x,hx,fun y hy => (eq_iff_iso R hs hy hx).mpr ((eq_iff_iso R hs hx hx).mp rfl)⟩

end Paper60.Weber
