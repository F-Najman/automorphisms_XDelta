import WeberScale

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

variable (hN : 2 ≤ N) {V : WeierstrassCurve Qbar} {z : ℍ}

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (mem_orb_self val_neg_one_nsmul neg_one_mem_Hpm)

theorem match_power {A : WeierstrassCurve ℂ} (e : Change A (curve z))
    (P : A.toAffine.Point) (hp : P ≠ 0) (Q : EC z) (hq : Q ≠ 0)
    (h : ∀ d : ℕ, d = 2 ∨ d = 3 → den d A ≠ 0 →
      powerVal d A P = powerVal d (curve z) Q) :
    ∃ f : Change A (curve z), f.e P = Q ∨ f.e P = - Q := by
  obtain ⟨u,hu,h₄,h₆⟩ := scale_exists (P := e.e P) (Q := Q) (by
    intro d hd hn
    rw [e.formula, power_change d hd]
    apply h d hd
    rw [← e.eq, den_change d hd]
    exact mul_ne_zero (pow_ne_zero _ e.param.u⁻¹.ne_zero) hn)
  let C : VariableChange ℂ := ⟨u,0,0,0⟩
  have he : (e.param * C) • curve z = A := by
    rw [mul_smul, show C • curve z = _ from scale_fix u h₄ h₆, e.eq]
  -- Use the specified coordinates of this particular change.
  obtain ⟨a,ha,b,hb,hf,hba,hab⟩ :=
    exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq (curve z) (e.param * C) he
  let i : A.toAffine.Point ≃+ EC z :=
    { toFun := a, invFun := b
      left_inv := fun P => DFunLike.congr_fun hba P
      right_inv := fun P => DFunLike.congr_fun hab P
      map_add' := a.map_add }
  refine ⟨⟨e.param * C,he,i,ha,hb,hf⟩, ?_⟩
  change i P = Q ∨ i P = -Q
  apply x_eq ((map_ne_zero_iff i i.injective).mpr hp) hq
  change xOf (A := curve z) (a P) = _
  rw [hf, x_formula _ he hp]
  rw [e.formula, x_formula _ _ hp] at hu
  rw [← hu, VariableChange.mul_def]
  simp only [C, Units.val_mul]
  ring

theorem presentation_of_powers [V.IsElliptic] (hN : 2 ≤ N) (Δ : Subgroup (ZMod N)ˣ)
    {s : XH V.toAffine.Point N Δ} (hj : (curve z).j = ι V.j)
    (P : V.toAffine.Point) (hp : addOrderOf P = N) (hs : s.val = orb Δ P)
    (h : ∀ d : ℕ, d = 2 ∨ d = 3 → den d V ≠ 0 →
      ι (powerVal d V P) = powerVal d (curve z) (point z (1 / (N : ℂ)))) :
    Nonempty (Presentation ι V s z) := by
  obtain ⟨e⟩ := Change.exists_of_j (U := V.map ι.toRingHom) (V := curve z)
    (by rw [map_j, hj]; rfl)
  have hn : P ≠ 0 := by
    intro h₀
    rw [h₀,addOrderOf_zero] at hp
    omega
  have hq : point z (1 / (N : ℂ)) ≠ 0 := by
    intro h₀
    have := point_order z N
    rw [h₀,addOrderOf_zero] at this
    omega
  obtain ⟨f, hf⟩ := match_power e (scalar ι V P)
    ((map_ne_zero_iff _ (ringPointMap_injective _ _)).mpr hn) _ hq (by
      intro d hd hd'
      rw [den_map] at hd'
      rw [scalar, power_map]
      exact h d hd ((map_ne_zero_iff _ ι.injective).mp hd'))
  refine ⟨f, ?_⟩
  change f.e.toAddMonoidHom '' (scalar ι V '' s.val) = orb Δ (point z (1 / (N : ℂ)))
  rw [hs, image_orb, image_orb, AddEquiv.coe_toAddMonoidHom]
  rcases hf with he | he
  · rw [he]
  · rw [he]
    have ht := nsmul_of_addOrderOf_eq (point_order z N)
    apply orb_eq_of_mem Δ ht
    exact ⟨-1, neg_one_mem_Hpm Δ, by rw [Units.val_neg, Units.val_one, val_neg_one_nsmul ht]⟩

end Paper60.Weber
