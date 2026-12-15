import Paper60.Row32.Modular

/-! # Relations in the normalizer quotient

The half-translation and the Fricke involution give a rotation of order
eight. The Fricke involution and the product of this rotation with the
cusp generator act on the rotation by the exponents 7 and 3.
-/

namespace Paper60.Row32

open NearHurwitzWork.L32
open Matrix Matrix.SpecialLinearGroup NormalizerLean
open scoped MatrixGroups

noncomputable section

def eN : NK := rN * cN
def e := psi eN

private abbrev mat (g : NK) := ((g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)

private theorem mat_mul (a b : NK) : mat (a * b) = mat a * mat b := rfl
private theorem mat_inv (a : NK) : mat a⁻¹ = (mat a).adjugate := by
  rw [mat, Subgroup.coe_inv, coe_inv]
private theorem mat_w : mat wN = (Real.sqrt 32)⁻¹ • !![0, -1;32, 0] := rfl
private theorem mat_r : mat rN = (Real.sqrt 32)⁻¹ • !![0, -1;32, 16] := by
  change ((W * S 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_mul, coe_W, coe_S, Matrix.smul_mul, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem mat_e : mat eN = (Real.sqrt 32)⁻¹ • !![-16, 3;416, -80] := by
  rw [eN, mat_mul, mat_r, Matrix.smul_mul]
  change _ • (_ * (C : Matrix (Fin 2) (Fin 2) ℝ)) = _
  rw [coe_C, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem w_sq : mat (wN ^ 2) = !![-1, 0;0, -1] := by
  rw [sq, mat_mul, mat_w]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
    (by norm_num) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem r_sq : mat (rN ^ 2) = !![-1, -1/2;16, 7] := by
  rw [sq, mat_mul, mat_r]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
    (by norm_num) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem r_four : mat (rN ^ 4) = !![-7, -3;96, 41] := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, mat_mul, r_sq, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem order_r : orderOf r = 8 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · change r ^ 4 ≠ 1
    rw [r, ← map_pow, Ne, psi_eq_one_iff]
    intro h
    obtain ⟨γ, hγ, _, hres⟩ := entries_of_mem h
    have hh := hγ 1 1
    change mat (rN ^ 4) 1 1 = _ at hh
    rw [r_four] at hh
    norm_num at hh
    have h41 : (41 : ℤ) = γ 1 1 := by exact_mod_cast hh
    rw [← h41] at hres
    exact absurd hres (by decide)
  · change r ^ 8 = 1
    rw [r, ← map_pow, psi_eq_one_iff]
    refine mem_K0_of _ (-239) (-102) 3264 1393 (by norm_num) ?_ (by decide) (by decide)
    change mat (rN ^ 8) = _
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, mat_mul, r_four, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem w_two : w * w = 1 := by
  rw [← sq, w, ← map_pow, psi_eq_one_iff]
  refine mem_K0_of _ (-1) 0 0 (-1) (by norm_num) ?_ (by decide) (by decide)
  change mat (wN ^ 2) = _
  rw [w_sq]
  norm_num

theorem w_r : w * r = r ^ 7 * w := by
  have ht : psi tN * psi tN = 1 := by
    rw [← sq, ← map_pow, psi_eq_one_iff]
    refine mem_K0_of _ 1 1 0 1 (by norm_num) ?_ (by decide) (by decide)
    rw [Subgroup.coe_pow]
    change ((S 2 ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [coe_S_pow]
    norm_num
  have hw : w * r = psi tN := by
    rw [show r = w * psi tN from map_mul psi _ _, ← mul_assoc, w_two, one_mul]
  have hr : r ^ 7 * r = 1 := by
    rw [← pow_succ, show 7 + 1 = orderOf r from order_r.symm]
    exact pow_orderOf_eq_one _
  have hw2 : r * (w * r) = w := by
    rw [hw, show r = w * psi tN from map_mul psi _ _, mul_assoc, ht, mul_one]
  nth_rw 2 [← hw2]
  rw [← mul_assoc, hr, one_mul]

theorem e_two : e * e = 1 := by
  rw [e, ← map_mul, psi_eq_one_iff]
  refine mem_K0_of _ 47 (-9) (-1248) 239 (by norm_num) ?_ (by decide) (by decide)
  change mat (eN * eN) = _
  rw [mat_mul, mat_e]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
    (by norm_num) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem e_w : e * w = w * e := by
  have h₁ : mat (eN * wN) = !![3, 1/2;-80, -13] := by
    rw [mat_mul, mat_e, mat_w]
    refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
      (by norm_num) ?_
    rw [mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have h₂ : mat (wN * eN) = !![-13, 5/2;-16, 3] := by
    rw [mat_mul, mat_w, mat_e]
    refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
      (by norm_num) ?_
    rw [mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [e, w, ← map_mul, ← map_mul, psi_eq_iff]
  refine mem_K0_of _ 177 (-34) (-1088) 209 (by norm_num) ?_ (by decide) (by decide)
  change mat ((eN * wN)⁻¹ * (wN * eN)) = _
  rw [mat_mul, mat_inv, h₁, h₂, adjugate_fin_two_of, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem e_r : e * r = r ^ 3 * e := by
  have h₁ : mat (eN * rN) = !![3, 2;-80, -53] := by
    rw [mat_mul, mat_e, mat_r]
    refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
      (by norm_num) ?_
    rw [mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hr : mat (rN * eN) = !![-13, 5/2;192, -37] := by
    rw [mat_mul, mat_r, mat_e]
    refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
      (by norm_num) ?_
    rw [mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have h₂ : mat (rN ^ 3 * eN) = !![-83, 16;1136, -219] := by
    rw [pow_succ, mul_assoc, mat_mul, hr, r_sq, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [e, r, ← map_pow, ← map_mul, ← map_mul, psi_eq_iff]
  refine mem_K0_of _ 2127 (-410) (-3232) 623 (by norm_num) ?_ (by decide) (by decide)
  change mat ((eN * rN)⁻¹ * (rN ^ 3 * eN)) = _
  rw [mat_mul, mat_inv, h₁, h₂, adjugate_fin_two_of, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

end
end Paper60.Row32
