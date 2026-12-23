import WeberPowers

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

local notation "Γb" => gammaDelta N ⊥
local notation "Gb" => Analytic.projectiveGroup Γb

local notation "qb" => (fun τ : ℍ => ofQuotient (Γ := Gb) (Quotient.mk'' τ))

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine

open ModularForm (E₄ E₆)
open private formExpansion one_mem_strictPeriods_group from CheckAnalyticFieldComparison

variable (hN : 2 ≤ N)

section Values
variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

def den (d : ℕ) (A : WeierstrassCurve K) := if d = 2 then A.c₄ else A.c₆

def powerVal (d : ℕ) (A : WeierstrassCurve K) : A.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => (12*x + A.b₂)^d / den d A

omit [DecidableEq K] [DecidableEq L] in
theorem den_map (d : ℕ) (A : WeierstrassCurve K) (f : K →+* L) :
    den d (A.map f) = f (den d A) := by
  simp [den, apply_ite f]

theorem power_map (d : ℕ) (A : WeierstrassCurve K) (f : K →+* L)
    (P : A.toAffine.Point) :
    powerVal d (A.map f) (ringPointMap A f P) = f (powerVal d A P) := by
  cases P with
  | zero => exact (map_zero f).symm
  | some x y h =>
    change (12*f x + (A.map f).b₂)^d / den d (A.map f) = _
    rw [powerVal, den_map, map_b₂, map_div₀, map_pow, map_add, map_mul, map_ofNat]

omit [DecidableEq K] in
theorem den_change (d : ℕ) (hd : d = 2 ∨ d = 3) (C : VariableChange K)
    (A : WeierstrassCurve K) : den d (C • A) =
      (↑C.u⁻¹ : K)^(2*d) * den d A := by
  rcases hd with rfl | rfl
  · exact variableChange_c₄ A C
  · exact variableChange_c₆ A C

theorem power_change (d : ℕ) (hd : d = 2 ∨ d = 3) (C : VariableChange K)
    {A B : WeierstrassCurve K} (h : C • B = A) (P : A.toAffine.Point) :
    powerVal d B (Point.equivOfVariableChangeEq h P) = powerVal d A P := by
  subst A
  cases P with
  | zero => rfl
  | some x y h =>
    change powerVal d B (Point.vcFun C B.toAffine (.some x y h)) = _
    rw [Point.vcFun, powerVal, powerVal, vcX, variableChange_b₂, den_change d hd]
    have hn := C.u.ne_zero
    by_cases hz : den d B = 0
    · simp [hz]
    have he : 12 * x + (↑C.u⁻¹ : K)^2 * (B.b₂ + 12 * C.r) =
        (↑C.u⁻¹ : K)^2 * (12 * ((C.u : K)^2 * x + C.r) + B.b₂) := by
      simp only [Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [he, mul_pow, pow_mul, mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ C.u⁻¹.ne_zero))]

end Values

local notation "MF" => ModularForm (Γb : Subgroup (GL (Fin 2) ℝ))

theorem first_square :
    formExpansion ((firstForm N).mul (firstForm N)) = formExpansion (firstForm N) ^ 2 := by
  unfold formExpansion
  rw [ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_group N ⊥),
    map_mul, sq]

theorem first_cube :
    formExpansion (-(((firstForm N).mul (firstForm N)).mul (firstForm N))) =
      -(formExpansion (firstForm N) ^ 3) := by
  let f := ((firstForm N).mul (firstForm N)).mul (firstForm N)
  have he : formExpansion f = formExpansion ((firstForm N).mul (firstForm N)) *
      formExpansion (firstForm N) := by
    unfold f formExpansion
    rw [ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_group N ⊥), map_mul]
  have hn : formExpansion (-⇑f) = -formExpansion f := by
    unfold formExpansion
    rw [ModularForm.qExpansion_neg one_pos (one_mem_strictPeriods_group N ⊥), map_neg]
  rw [hn, he, first_square, pow_succ _ 2]

theorem square_value (h : Compatible ι κ) (z : ℍ) (hz : E₄ z ≠ 0) :
    fourierMeromorphic N ⊥ ι (corrected κ hN 2) (qb z) =
      ((firstForm N z ^ 2 / E₄ z : ℂ) : OnePoint ℂ) := by
  let g : MF 4 := restrictForm (Subgroup.map_le_range _ _) E₄
  obtain ⟨R,he,ha⟩ := ratio (N := N) (Δ := ⊥) ((firstForm N).mul (firstForm N)) g e4_exp_ne
  have hh : fourierMeromorphic N ⊥ ι (corrected κ hN 2) = R := by
    apply (show Function.Injective (analyticQExpansion N ⊥) from (analyticQExpansion N ⊥).injective)
    rw [he, square_exp hN h, first_square]
    rfl
  rw [hh, sq]
  exact ha z hz

theorem cube_value (h : Compatible ι κ) (z : ℍ) (hz : E₆ z ≠ 0) :
    fourierMeromorphic N ⊥ ι (corrected κ hN 3) (qb z) =
      ((-(firstForm N z ^ 3) / E₆ z : ℂ) : OnePoint ℂ) := by
  let g : MF 6 := restrictForm (Subgroup.map_le_range _ _) E₆
  obtain ⟨R,he,ha⟩ := ratio (N := N) (Δ := ⊥)
    (-(((firstForm N).mul (firstForm N)).mul (firstForm N))) g e6_exp_ne
  have hh : fourierMeromorphic N ⊥ ι (corrected κ hN 3) = R := by
    apply (show Function.Injective (analyticQExpansion N ⊥) from (analyticQExpansion N ⊥).injective)
    rw [he, cube_exp hN h]
    exact congrArg (fun x => x / formExpansion E₆) (first_cube (N := N)).symm
  rw [hh, pow_succ, sq]
  exact ha z hz

theorem power_value (h : Compatible ι κ) (z : ℍ) (d : ℕ) (hd : d = 2 ∨ d = 3)
    (hz : den d (curve z) ≠ 0) :
    fourierMeromorphic N ⊥ ι (corrected κ hN d) (qb z) =
      ((powerVal d (curve z) (point z (1 / (N : ℂ))) : ℂ) : OnePoint ℂ) := by
  have hx : (1 / (N : ℂ)) ∉ (pair z).lattice := by
    rw [← point_zero]
    intro he
    have := point_order z N
    rw [he, addOrderOf_zero] at this
    omega
  have hw : firstForm N z =
      12 * ((2 * π * Complex.I) ^ 2)⁻¹ * (pair z).weierstrassP (1 / (N : ℂ)) := by
    have h₀ : (1 : ZMod N).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
    have e := (PeriodPair.exists_gamma1_two_eq_weierstrassP_and_slash_and_qExpansion_coeff N).choose_spec.1
      PeriodPair.ofTau (fun _ => ⟨rfl,rfl⟩) 1 z
    rw [h₀, Nat.cast_one] at e
    exact e
  have hb : (curve z).b₂ = 0 := by simp [curve, WeierstrassCurve.b₂]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [point, PeriodPair.toPoint_of_notMem _ _ hx, powerVal, hb]
  rcases hd with rfl | rfl
  · change (curve z).c₄ ≠ 0 at hz
    rw [c4] at hz
    have he := right_ne_zero_of_mul hz
    rw [square_value hN h z he, hw, mul_pow _ Complex.I, Complex.I_sq, show den 2 (curve z) = _ from c4 z]
    apply congrArg OnePoint.some
    field_simp
    ring
  · change (curve z).c₆ ≠ 0 at hz
    rw [c6] at hz
    have he := right_ne_zero_of_mul hz
    rw [cube_value hN h z he, hw, mul_pow _ Complex.I, Complex.I_sq, show den 3 (curve z) = _ from c6 z]
    apply congrArg OnePoint.some
    field_simp
    ring

end Paper60.Weber
