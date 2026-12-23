import WeberExtension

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

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A marked quotient over the algebraic closure, with rational functions
over that field and the exact specified kernel. -/
structure BarIsogeny (s : XH V.toAffine.Point N Δ)
    (C : Submodule ℤ V.toAffine.Point) (t : XH U.toAffine.Point N Δ) where
  map : V.toAffine.Point →+ U.toAffine.Point
  rational : map ∈ rationalHomSet Qbar V U
  surjective : Function.Surjective map
  kernel : map.toIntLinearMap.ker = C
  marked : map '' s.val = t.val

namespace Presentation

variable [V.IsElliptic] [U.IsElliptic] (p : Presentation ι V s z) (q : Presentation ι U t w)

theorem lift_map (α : V.toAffine.Point →+ U.toAffine.Point)
    (hα : α ∈ rationalHomSet Qbar V U) :
    ∃ β : EC z →+ EC w, Rational (z := z) (w := w) β ∧
      ∀ P, β (p.embed P) = q.embed (α P) := by
  obtain ⟨b,hb,h⟩ := extend ι α hα
  have h₁ := comp_mem_rationalHomSet ℂ (curve z) (V.map ι.toRingHom) (U.map ι.toRingHom)
    p.iso.backward hb
  refine ⟨_, comp_mem_rationalHomSet ℂ _ _ _ h₁ q.iso.forward, fun P => ?_⟩
  change q.iso.e (b (p.iso.e.symm (p.iso.e _))) = q.iso.e _
  rw [p.iso.e.symm_apply_apply, h]

theorem descend_map (β : EC z →+ EC w) (hβ : Rational (z := z) (w := w) β) :
    ∃ α ∈ rationalHomSet Qbar V U, ∀ P, β (p.embed P) = q.embed (α P) := by
  have h₁ := comp_mem_rationalHomSet ℂ (V.map ι.toRingHom) (curve z) (curve w)
    p.iso.forward hβ
  have h₂ := comp_mem_rationalHomSet ℂ (V.map ι.toRingHom) (curve w) (U.map ι.toRingHom)
    h₁ q.iso.backward
  obtain ⟨a,ha,h⟩ := descend (V := V) (U := U) ι _ h₂
  refine ⟨a,ha,fun P => ?_⟩
  exact q.iso.e.symm_apply_eq.mp (h P)

omit [V.IsElliptic] [U.IsElliptic] in
theorem marks_iff {α : V.toAffine.Point →+ U.toAffine.Point} {β : EC z →+ EC w}
    (h : ∀ P, β (p.embed P) = q.embed (α P)) :
    β '' (marking Δ z).val = (marking Δ w).val ↔ α '' s.val = t.val := by
  rw [← p.marking_image, ← q.marking_image, Set.image_image,
    show (fun x => β (p.embed x)) = (fun x => q.embed (α x)) from funext h,
    ← Set.image_image]
  exact (Set.image_injective.mpr q.injective).eq_iff

omit [U.IsElliptic] in
theorem kernel_down {α : V.toAffine.Point →+ U.toAffine.Point} {β : EC z →+ EC w}
    (h : ∀ P, β (p.embed P) = q.embed (α P)) (C : Lines ℓ V.toAffine.Point)
    (hk : β.toIntLinearMap.ker = (p.lines ℓ C).val) : α.toIntLinearMap.ker = C.val := by
  ext P
  change α P = 0 ↔ _
  rw [← p.mem_lines, ← hk]
  change α P = 0 ↔ β (p.embed P) = 0
  rw [h, map_eq_zero_iff _ q.injective]

omit [U.IsElliptic] in
theorem kernel_up {α : V.toAffine.Point →+ U.toAffine.Point} {β : EC z →+ EC w}
    (h : ∀ P, β (p.embed P) = q.embed (α P)) (C : Lines ℓ V.toAffine.Point)
    (hk : α.toIntLinearMap.ker = C.val) (hf : Finite β.ker) :
    β.toIntLinearMap.ker = (p.lines ℓ C).val := by
  ext P
  constructor
  · intro hp
    let P' : β.ker := ⟨P, hp⟩
    let n := Nat.card β.ker
    have : NeZero n := ⟨Nat.card_pos.ne'⟩
    have hn : n • P = 0 := congrArg Subtype.val
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard P'))
    obtain ⟨Q, rfl⟩ := p.torsion n P hn
    rw [p.mem_lines, ← hk]
    change β (p.embed Q) = 0 at hp
    rw [h, map_eq_zero_iff _ q.injective] at hp
    exact hp
  · rw [p.lines_val]
    rintro ⟨Q,hQ,rfl⟩
    rw [← hk] at hQ
    change β (p.embed Q) = 0
    rw [h, map_eq_zero_iff _ q.injective]
    exact hQ

omit [U.IsElliptic] in
theorem nonzero_of_kernel (C : Lines ℓ V.toAffine.Point)
    {α : V.toAffine.Point →+ U.toAffine.Point} (hk : α.toIntLinearMap.ker = C.val) :
    α ≠ 0 := by
  intro hn
  have he : ∀ x : V.toAffine.Point, x ∈ C.val := fun x => by
    rw [← hk]
    change α x = 0
    rw [hn]; rfl
  have hcard : Nat.card (Torsion ℓ V.toAffine.Point) = ℓ := by
    rw [← C.property] -- compare subtypes without enumerating the curve
    exact Nat.card_congr (Equiv.subtypeEquivProp (funext fun x => propext
      (iff_of_true (by rw [C.property]; exact line_annihilate C ⟨x, he x⟩) (he x))))
  rw [torsion_card] at hcard
  have h := (Fact.out : ℓ.Prime).one_lt
  nlinarith

include q in
theorem isogeny_iff (C : Lines ℓ V.toAffine.Point) :
    Nonempty (Isogeny Δ (p.lines ℓ C).val w) ↔ Nonempty (BarIsogeny s C.val t) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨a,ha,h⟩ := p.descend_map q f.map f.rational
    have hk := p.kernel_down q h C f.kernel
    exact ⟨a, ha, surjective_of_mem_rationalHomSet Qbar ha (nonzero_of_kernel C hk),
      hk, (p.marks_iff q h).mp f.marked⟩
  · rintro ⟨g⟩
    obtain ⟨b,hb,h⟩ := p.lift_map q g.map g.rational
    have hn : b ≠ 0 := by
      intro hh
      apply nonzero_of_kernel C g.kernel
      ext P
      apply q.injective
      rw [← h, hh]
      exact (map_zero q.embed).symm
    exact ⟨b, hb, surjective_of_mem_rationalHomSet ℂ hb hn,
      p.kernel_up q h C g.kernel (finite_kernel hb hn), (p.marks_iff q h).mpr g.marked⟩

end Presentation
end Paper60.Weber
