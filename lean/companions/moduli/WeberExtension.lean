import WeberTorsion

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

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

variable {V U : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ} {t : XH U.toAffine.Point N Δ}
  {z w : ℍ}

open P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply.WeierstrassCurve.RatHomExtend
  (finite_setOf_X_eq)

/-- Rationality over the smaller field gives rationality with complex coefficients. -/
theorem rational_extend {K : Type} [Field K] [DecidableEq K] [Algebra Qbar K]
    {β : (V.baseChange K).toAffine.Point →+ (U.baseChange K).toAffine.Point}
    (h : β ∈ rationalHomSet K V U) :
    β ∈ rationalHomSet K (V.baseChange K) (U.baseChange K) := by
  rcases h with h | ⟨p,q,r,s,B,hB,h⟩
  · exact Or.inl h
  let m := Polynomial.mapRingHom (algebraMap Qbar K)
  refine Or.inr ⟨p.map m,q.map m,r.map m,s.map m,B,hB,fun x y hxy hx => ?_⟩
  have he (f : Polynomial (Polynomial Qbar)) : evalEvalBC K (f.map m) x y =
      evalEvalBC K f x y := by
    simp [evalEvalBC, m, Algebra.algebraMap_self]
  simp only [he]
  exact h x y hxy hx

theorem finite_kernel {A B : WeierstrassCurve ℂ} {f : A.toAffine.Point →+ B.toAffine.Point}
    (hf : f ∈ rationalHomSet ℂ A B) (hn : f ≠ 0) : Finite f.ker := by
  obtain ⟨_,_,_,_,S,hS,h⟩ := hf.resolve_left hn
  have hfin : (insert (0 : (A.baseChange ℂ).toAffine.Point)
      (⋃ b ∈ S, {P : (A.baseChange ℂ).toAffine.Point |
        ∃ x y h, P = .some x y h ∧ x = b})).Finite :=
    Set.Finite.insert _ (Set.Finite.biUnion hS fun b _ => finite_setOf_X_eq ℂ A _)
  apply Set.finite_coe_iff.mpr
  apply hfin.subset
  rintro (_|⟨x,y,hxy⟩) hp
  · exact Set.mem_insert _ _
  · have hx : x ∈ S := by
      by_contra he
      obtain ⟨-, -, h', hv⟩ := h x y hxy he
      exact Point.some_ne_zero h' (hv.symm.trans hp)
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr
      ⟨hx, x, y, hxy, rfl, rfl⟩⟩)

section Comparison
variable [V.IsElliptic] [U.IsElliptic]

theorem extend (ι : Qbar →ₐ[ℚ] ℂ) (α : V.toAffine.Point →+ U.toAffine.Point)
    (h : α ∈ rationalHomSet Qbar V U) :
    ∃ β ∈ rationalHomSet ℂ (V.map ι.toRingHom) (U.map ι.toRingHom),
      ∀ P, β (scalar ι V P) = scalar ι U (α P) := by
  let : Algebra Qbar ℂ := ι.toRingHom.toAlgebra
  obtain ⟨β, hβ, hb⟩ :=
    exists_mem_rationalHomSet_apply_map_eq_map_apply Qbar ℂ V U h
  refine ⟨β, rational_extend (V := V) (U := U) hβ, fun P => ?_⟩
  have he (A : WeierstrassCurve Qbar) (Q : A.toAffine.Point) :
      Point.map (W' := A.toAffine) (IsScalarTower.toAlgHom Qbar Qbar ℂ) Q = scalar ι A Q := by
    cases Q <;> rfl
  rw [← he V, ← he U]
  exact hb P

theorem descend (ι : Qbar →ₐ[ℚ] ℂ)
    (β : (V.map ι.toRingHom).toAffine.Point →+ (U.map ι.toRingHom).toAffine.Point)
    (h : β ∈ rationalHomSet ℂ (V.map ι.toRingHom) (U.map ι.toRingHom)) :
    ∃ α ∈ rationalHomSet Qbar V U, ∀ P, β (scalar ι V P) = scalar ι U (α P) := by
  let : Algebra Qbar ℂ := ι.toRingHom.toAlgebra
  obtain ⟨α, hα, ha⟩ :=
    exists_mem_rationalHomSet_apply_map_eq_map_apply_of_mem_rationalHomSet_baseChange ℂ V U h
  refine ⟨α, hα, fun P => ?_⟩
  have he (A : WeierstrassCurve Qbar) (Q : A.toAffine.Point) :
      Point.map (W' := A.toAffine) (IsScalarTower.toAlgHom Qbar Qbar ℂ) Q = scalar ι A Q := by
    cases Q <;> rfl
  rw [← he V, ← he U]
  exact ha P

end Comparison

end Paper60.Weber
