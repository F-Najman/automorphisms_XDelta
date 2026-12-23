import MarkedValues
import FibreDiamond

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.Descent Paper60.OggPort ModularCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Classical

noncomputable section

namespace Paper60.Arithmetic

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

open NeronModelInfra
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH (orb)

namespace RationalCurve

set_option quotPrecheck false
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)

variable (hN : 2 ≤ N) {a : Qbar} (h₀ : a ≠ 0) (h₁ : a ≠ 1728)

local notation "Pt" => SchemeHomOver base R.model.toBase
local notation "E" => ((fibreCurve a).baseChange Qbar).toAffine.Point

/-- The arithmetic marking on a geometric fibre, with Weber normalization. -/
def ordinary (hN : 2 ≤ N) (h₀ : a ≠ 0) (h₁ : a ≠ 1728) :
    {x : Pt // R.HasJ x a} ≃ Marking N Δ a :=
  (R.finiteFibre a).symm.trans (finite_fibre N Δ κ hN h₀ h₁).choose

theorem ordinary_spec (x : {x : Pt // R.HasJ x a}) :
    Specializes N Δ (orbitCoeff N Δ κ hN) (R.points.symm x.val) (R.ordinary hN h₀ h₁ x) :=
  (finite_fibre N Δ κ hN h₀ h₁).choose_spec ((R.finiteFibre a).symm x)

theorem ordinary_iff (x : {x : Pt // R.HasJ x a}) (s : Marking N Δ a) :
    R.ordinary hN h₀ h₁ x = s ↔ Specializes N Δ (orbitCoeff N Δ κ hN) (R.points.symm x.val) s :=
  ⟨fun h => h ▸ R.ordinary_spec hN h₀ h₁ x,
    specializes_unique N Δ κ hN h₀ h₁ _ _ _ (R.ordinary_spec hN h₀ h₁ x)⟩

theorem ordinary_galois (r : Gal) (h₀' : r a ≠ 0) (h₁' : r a ≠ 1728)
    (x : {x : Pt // R.HasJ x a}) (y : {y : Pt // R.HasJ y (r a)})
    (hy : y.val.val = specAut r ≫ x.val.val) :
    markingPoly N Δ (R.ordinary hN h₀' h₁' y) =
      (markingPoly N Δ (R.ordinary hN h₀ h₁ x)).map (r : Qbar →+* Qbar) := by
  obtain ⟨π, π', hπ, hπ', hr⟩ := finite_fibre_galois N Δ κ hN r h₀ h₁
  let v := (R.finiteFibre a).symm x
  let w : PlaceOver N Δ (r a) := ⟨cyclotomicDiamondGalois N Δ κ r • v.val,
    galois_isOver N Δ κ hN r v.property⟩
  have hw : w.val = R.points.symm y.val := by
    apply R.points.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [hy, show w.val = _ from rfl, R.points_galois]
    change specAut r ≫ (R.points (R.points.symm x.val)).val = _
    rw [Equiv.apply_symm_apply]
  have hw' := hπ' w
  rw [hw] at hw'
  rw [(R.ordinary_iff hN h₀' h₁' y _).mpr hw', (R.ordinary_iff hN h₀ h₁ x _).mpr (hπ v)]
  exact hr v

/-- This is genuine coordinate transport of the point defining the orbit. -/
theorem ordinary_galois_point (r : Gal) (h₀' : r a ≠ 0) (h₁' : r a ≠ 1728)
    (x : {x : Pt // R.HasJ x a}) (y : {y : Pt // R.HasJ y (r a)})
    (hy : y.val.val = specAut r ≫ x.val.val) :
    ∃ T : E →+ ((fibreCurve (r a)).baseChange Qbar).toAffine.Point,
      (∀ (u v : Qbar) (h : ((fibreCurve a).baseChange Qbar).toAffine.Nonsingular u v),
        ∃ h', T (.some u v h) = .some (r u) (r v) h') ∧
      ∀ P : E, addOrderOf P = N → (R.ordinary hN h₀ h₁ x).val = orb Δ P →
        (R.ordinary hN h₀' h₁' y).val = orb Δ (T P) := by
  obtain ⟨T, ht, -, ho, hp⟩ := exists_galTransport N Δ r a
  refine ⟨T, ht, fun P hP he => ?_⟩
  have e : R.ordinary hN h₀ h₁ x = ⟨orb Δ P, P, hP, rfl⟩ := Subtype.ext he
  let hQ := (ho P).trans hP
  suffices R.ordinary hN h₀' h₁' y = ⟨orb Δ (T P), T P, hQ, rfl⟩ from congrArg Subtype.val this
  apply markingPoly_injective N Δ hN h₀' h₁'
  rw [R.ordinary_galois hN h₀ h₁ r h₀' h₁' x y hy, e,
    markingPoly_mk, markingPoly_mk, orbitPoly_eq_orbitPolyW, orbitPoly_eq_orbitPolyW]
  · exact (hp P).symm
  · exact hQ
  · exact hP

theorem ordinary_diamond (d : (ZMod N)ˣ) (x y : {x : Pt // R.HasJ x a})
    (hy : y.val = R.points (diamondAutHBar N Δ d • R.points.symm x.val))
    (P : E) (hP : addOrderOf P = N) (he : (R.ordinary hN h₀ h₁ x).val = orb Δ P) :
    (R.ordinary hN h₀ h₁ y).val = orb Δ ((d : ZMod N).val • P) := by
  have e : R.ordinary hN h₀ h₁ x = ⟨orb Δ P, P, hP, rfl⟩ := Subtype.ext he
  obtain ⟨ho, h⟩ := finite_fibre_diamond N Δ κ hN h₀ h₁ d ((R.finiteFibre a).symm x) P hP
    ((R.ordinary_iff hN h₀ h₁ x _).mp e)
  suffices R.ordinary hN h₀ h₁ y = ⟨orb Δ ((d : ZMod N).val • P), _, ho, rfl⟩ from
    congrArg Subtype.val this
  apply (R.ordinary_iff hN h₀ h₁ y _).mpr
  rw [hy, Equiv.symm_apply_apply]
  exact h

end RationalCurve
end Paper60.Arithmetic
