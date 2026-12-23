import Paper60.Row30.Net

/-! # The discriminant of the level 30 net

The determinant has three linear factors and one conic over ℚ(√5). Scaling
the conjugate line coordinates suitably makes the conic rational and invariant
under interchanging the last two coordinates.
-/

namespace Paper60.Row30
open Matrix
set_option autoImplicit false

set_option maxHeartbeats 1500000 in
/-- Determinant in the rational parameter coordinates. -/
theorem det_net (t : V3) :
    (net t).det = -2 * (t 0 - t 1 + t 2) *
      (t 0 ^ 2 + t 0 * t 1 + 3 * t 0 * t 2 - t 1 ^ 2 - t 1 * t 2 + t 2 ^ 2) *
      (3 * t 0 ^ 2 + 2 * t 0 * t 1 + t 0 * t 2 + t 1 ^ 2 + t 1 * t 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net, H₁, H₂, H₃]
  norm_num [Fin.succAbove, Fin.predAbove]
  ring

namespace Disc

noncomputable section

def root : ℂ := ↑(Real.sqrt 5)

theorem root_sq : root ^ 2 = 5 := by
  rw [root, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def lines : M3 :=
  !![1, -1, 1;
    (3 - root) / 2, (root - 1) / 2, 1;
    (3 + root) / 2, (-root - 1) / 2, 1]

theorem lines_unit : IsUnit lines.det := by
  have h : lines.det = -root := by
    simp [lines, Matrix.det_fin_three]
    ring
  rw [isUnit_iff_ne_zero, h, neg_ne_zero]
  intro hz
  have := root_sq
  norm_num [hz] at this

def conic (x y z : ℂ) : ℂ :=
  20 * x ^ 2 - 25 * x * (y + z) + 8 * (y ^ 2 + z ^ 2) + 14 * y * z

def form (v : V3) : ℂ := v 0 * v 1 * v 2 * conic (v 0) (v 1) (v 2)

private theorem pair_eq (t : V3) :
    (lines *ᵥ t) 1 * (lines *ᵥ t) 2 =
      t 0 ^ 2 + t 0 * t 1 + 3 * t 0 * t 2 - t 1 ^ 2 - t 1 * t 2 + t 2 ^ 2 := by
  simp [lines, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination -((t 0 - t 1) ^ 2 / 4) * root_sq

private theorem conic_eq (t : V3) :
    conic ((lines *ᵥ t) 0) ((lines *ᵥ t) 1) ((lines *ᵥ t) 2) =
      5 * (3 * t 0 ^ 2 + 2 * t 0 * t 1 + t 0 * t 2 + t 1 ^ 2 + t 1 * t 2) := by
  simp [conic, lines, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination ((t 0 - t 1) ^ 2 / 2) * root_sq

theorem form_lines (t : V3) : form (lines *ᵥ t) = (-5 / 2) * (net t).det := by
  have h : (lines *ᵥ t) 0 = t 0 - t 1 + t 2 := by
    simp [lines, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  rw [form, mul_assoc ((lines *ᵥ t) 0), pair_eq, conic_eq, h, det_net]
  ring

def change (B : M3) : M3 := lines * B * lines⁻¹

theorem det_change (B : M3) : (change B).det = B.det := by
  rw [change, Matrix.det_mul, Matrix.det_mul, mul_comm lines.det, mul_assoc,
    ← Matrix.det_mul, Matrix.mul_nonsing_inv lines lines_unit, Matrix.det_one, mul_one]

theorem form_change {B : M3} {c : ℂ}
    (h : ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det) (v : V3) :
    form (change B *ᵥ v) = c * form v := by
  have hv : lines *ᵥ lines⁻¹ *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv lines lines_unit, Matrix.one_mulVec]
  rw [change, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, form_lines, h,
    mul_left_comm, ← form_lines, hv]

theorem change_cancel {B B' : M3} {u : ℂ} (h : change B = u • change B') :
    B = u • B' := by
  have k := congrArg (fun A : M3 => lines⁻¹ * (A * lines)) h
  simpa only [change, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.nonsing_inv_mul_cancel_right _ _ lines_unit,
    Matrix.nonsing_inv_mul_cancel_left _ _ lines_unit] using k

end
end Disc
end Paper60.Row30
