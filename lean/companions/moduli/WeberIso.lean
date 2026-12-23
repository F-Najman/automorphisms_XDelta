import WeberOrbit
import WeberEmbedding
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq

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
  (orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

/-- A change of Weierstrass coordinates realized in both directions
by rational group homomorphisms. -/
structure Change (U V : WeierstrassCurve ℂ) where
  param : VariableChange ℂ
  eq : param • V = U
  e : U.toAffine.Point ≃+ V.toAffine.Point
  forward : e.toAddMonoidHom ∈ rationalHomSet ℂ U V
  backward : e.symm.toAddMonoidHom ∈ rationalHomSet ℂ V U
  formula : ∀ P, e P = Point.equivOfVariableChangeEq eq P

namespace Change
variable {U V : WeierstrassCurve ℂ}

theorem nonempty (C : VariableChange ℂ) (h : C • V = U) : Nonempty (Change U V) := by
  obtain ⟨f, hf, g, hg, he, h₁, h₂⟩ :=
    exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq V C h
  let e : U.toAffine.Point ≃+ V.toAffine.Point :=
    { toFun := f
      invFun := g
      left_inv := fun P => DFunLike.congr_fun h₁ P
      right_inv := fun P => DFunLike.congr_fun h₂ P
      map_add' := f.map_add }
  exact ⟨C, h, e, hf, hg, he⟩

theorem exists_of_j [U.IsElliptic] [V.IsElliptic] (h : U.j = V.j) : Nonempty (Change U V) := by
  obtain ⟨C, hc⟩ := exists_variableChange_of_j_eq V U h.symm
  exact nonempty C hc

private theorem wv_formula (C : VariableChange ℂ) (h : C • V = U) (P : U.toAffine.Point) :
    wv V (Point.equivOfVariableChangeEq h P) = wv U P := by
  subst U
  cases P with
  | zero => rfl
  | some x y h =>
    change wv V (Point.vcFun C V.toAffine (.some x y h)) = _
    rw [Point.vcFun, wv_some, wv_some, variableChange_c₄, variableChange_c₆, variableChange_b₂,
      vcX]
    by_cases h₆ : V.c₆ = 0
    · simp [h₆]
    have hn := C.u.ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring

theorem preserves (e : Change U V) (P : U.toAffine.Point) :
    wv V (e.e P) = wv U P := by rw [e.formula, wv_formula]

theorem orbit (e : Change U V) (P : U.toAffine.Point) :
    orbitPolyW N Δ V (e.e P) = orbitPolyW N Δ U P := by
  unfold orbitPolyW
  apply Finset.prod_congr rfl
  intro u _
  rw [← map_nsmul, e.preserves]

end Change

theorem separate (hN : 2 ≤ N) (V : WeierstrassCurve ℂ)
    (h₄ : V.c₄ ≠ 0) (h₆ : V.c₆ ≠ 0) {P Q : V.toAffine.Point}
    (hP : addOrderOf P = N) (hQ : addOrderOf Q = N)
    (hp : orbitPolyW N Δ V P = orbitPolyW N Δ V Q) : orb Δ P = orb Δ Q := by
  have he : V.baseChange ℂ = V := V.map_id
  obtain ⟨e, -, -, horb⟩ := exists_pointEquiv_orbitPolyW N Δ he
  have hP' : addOrderOf (e.symm P) = N := (e.symm.addOrderOf_eq _).trans hP
  have hQ' : addOrderOf (e.symm Q) = N := (e.symm.addOrderOf_eq _).trans hQ
  have hh : orbitPoly V N Δ (e.symm P) = orbitPoly V N Δ (e.symm Q) := by
    rw [orbitPoly_eq_orbitPolyW, orbitPoly_eq_orbitPolyW, ← horb, ← horb,
      e.apply_symm_apply, e.apply_symm_apply, hp]
  have hm := mem_orb_of_orbitPoly_eq V N Δ hN (by rw [he]; exact h₄)
    (by rw [he]; exact h₆) hP' hQ' hh
  have h := congrArg (Set.image e.toAddMonoidHom)
    (orb_eq_of_mem Δ (nsmul_of_addOrderOf_eq hP') hm)
  rw [image_orb, image_orb] at h
  simpa only [AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply] using h.symm

end Paper60.Weber
