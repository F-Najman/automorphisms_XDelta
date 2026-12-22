import WeberPowerBar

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

variable {V A B : WeierstrassCurve ℂ} {z : ℍ}

def xOf {A : WeierstrassCurve ℂ} : A.toAffine.Point → ℂ
  | .zero => 0
  | .some x _ _ => x

theorem x_formula (C : VariableChange ℂ) (h : C • B = A)
    {P : A.toAffine.Point} (hp : P ≠ 0) :
    xOf (Point.equivOfVariableChangeEq h P) = (C.u : ℂ)^2 * xOf P + C.r := by
  subst A
  cases P with
  | zero => exact (hp rfl).elim
  | some => rfl

theorem x_eq {P Q : A.toAffine.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : xOf P = xOf Q) : P = Q ∨ P = - Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some => exact Point.X_eq_iff.mp hx

theorem den_or (z : ℍ) : (curve z).c₄ ≠ 0 ∨ (curve z).c₆ ≠ 0 := by
  by_contra! h
  have hc := (curve z).c_relation
  rw [h.1,h.2] at hc
  have hd := (pair z).discriminant_ne_zero.weierstrassCurve_Δ_ne_zero
  norm_num [hd,curve] at hc

theorem short_power (P : EC z) (d : ℕ) (hd : d = 2 ∨ d = 3) :
    powerVal d (curve z) P = (12 * xOf P)^d / den d (curve z) := by
  cases P with
  | zero => rcases hd with rfl | rfl <;> simp [powerVal,xOf]
  | some x y h =>
    have hb : (curve z).b₂ = 0 := by simp [curve, WeierstrassCurve.b₂]
    rw [powerVal, hb, add_zero, xOf]

theorem scale_exists {P Q : EC z}
    (h : ∀ d : ℕ, d = 2 ∨ d = 3 → den d (curve z) ≠ 0 →
      powerVal d (curve z) P = powerVal d (curve z) Q) :
    ∃ u : ℂˣ, (u : ℂ)^2 * xOf P = xOf Q ∧
      ((curve z).c₄ ≠ 0 → (u : ℂ)^4 = 1) ∧ ((curve z).c₆ ≠ 0 → (u : ℂ)^6 = 1) := by
  have he (d : ℕ) (hd : d = 2 ∨ d = 3) (hn : den d (curve z) ≠ 0) :
      xOf P ^ d = xOf Q ^ d := by
    have hh := h d hd hn
    rw [short_power _ d hd, short_power _ d hd, div_left_inj₀ hn, mul_pow, mul_pow,
      mul_right_inj' (pow_ne_zero _ (by norm_num : (12 : ℂ) ≠ 0))] at hh
    exact hh
  have h₀ : xOf P = 0 ↔ xOf Q = 0 := by
    rcases den_or z with h₄ | h₆
    · simpa only [sq_eq_zero_iff] using congrArg (· = 0) (he 2 (.inl rfl) h₄) |>.to_iff
    · simpa using congrArg (· = 0) (he 3 (.inr rfl) h₆) |>.to_iff
  by_cases hp : xOf P = 0
  · exact ⟨1,by simp [hp,h₀.mp hp]⟩
  have hn := div_ne_zero (mt h₀.mpr hp) hp
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (xOf Q / xOf P) (n := 2) (by decide)
  have hu₀ : u ≠ 0 := fun h₁ => hn (by rw [← hu,h₁]; norm_num)
  refine ⟨Units.mk0 u hu₀, ?_, ?_, ?_⟩
  · exact (eq_div_iff hp).mp hu
  · intro hn'
    change u^4 = 1
    rw [show 4 = 2*2 from rfl, pow_mul, hu, div_pow, ← he 2 (.inl rfl) hn',
      div_self (pow_ne_zero _ hp)]
  · intro hn'
    change u^6 = 1
    rw [show 6 = 2*3 from rfl, pow_mul, hu, div_pow, ← he 3 (.inr rfl) hn',
      div_self (pow_ne_zero _ hp)]

theorem scale_fix (u : ℂˣ) (hu : (curve z).c₄ ≠ 0 → (u : ℂ)^4 = 1)
    (hu' : (curve z).c₆ ≠ 0 → (u : ℂ)^6 = 1) :
    (⟨u,0,0,0⟩ : VariableChange ℂ) • curve z = curve z := by
  have h₄ : (↑u⁻¹ : ℂ)^4 * (curve z).a₄ = (curve z).a₄ := by
    by_cases h : (curve z).a₄ = 0
    · rw [h,mul_zero]
    have hn : (curve z).c₄ ≠ 0 := by
      simpa [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] using h
    rw [Units.val_inv_eq_inv_val, inv_pow, hu hn, inv_one, one_mul]
  have h₆ : (↑u⁻¹ : ℂ)^6 * (curve z).a₆ = (curve z).a₆ := by
    by_cases h : (curve z).a₆ = 0
    · rw [h,mul_zero]
    have hn : (curve z).c₆ ≠ 0 := by
      simpa [curve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆] using h
    rw [Units.val_inv_eq_inv_val, inv_pow, hu' hn, inv_one, one_mul]
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, zero_mul, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero, sub_zero, h₄, h₆] <;> simp [curve]

end Paper60.Weber
