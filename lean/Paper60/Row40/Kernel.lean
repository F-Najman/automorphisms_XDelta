import Paper60.Row40.Centralizer
import Paper60.Row40.Lines

/-! # The common projective kernel has at most sixteen elements -/
namespace Paper60.Row40
open Matrix Lines
noncomputable section

def Isometry (V : M5) : Prop :=
  Vᵀ * H₁ * V = H₁ ∧ Vᵀ * H₂ * V = H₂ ∧ Vᵀ * H₃ * V = H₃

private def H := H₁ + H₃

private theorem comm {V T W : M5} {c : ℂ}
    (hv : Vᵀ * H * V = H) (ht : Vᵀ * W * V = W)
    (hw : H * T = c • W) : T * V = V * T := by
  have hd : H.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
      Fin.succAbove, Fin.predAbove, H, H₁, H₃]
  have hinv : V.det ≠ 0 := by
    have e := congrArg Matrix.det hv
    rw [Matrix.det_mul] at e
    intro hz
    exact hd (by rw [← e, hz, mul_zero])
  have hi : IsUnit (Vᵀ * H) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hinv hd))
  apply hi.mul_right_inj.mp
  calc
    _ = c • (Vᵀ * W * V) := by
      rw [← mul_assoc, mul_assoc Vᵀ, hw, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [ht, ← mul_assoc, hv, hw]

theorem isometry_shape {V : M5} (h : Isometry V) :
    V = shape (V 0 0) (V 1 1) (V 2 2) (V 4 3) (V 4 4) := by
  have hh : Vᵀ * H * V = H := by rw [H, Matrix.mul_add, Matrix.add_mul, h.1, h.2.2]
  have hf : H * F = (10:ℂ) • H₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H,H₁,H₃,F,mul_apply,Fin.sum_univ_succ]
  have hg : H * G = (5:ℂ) • H₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H,H₁,H₂,H₃,G,mul_apply,Fin.sum_univ_succ]
  exact centralizer_shape V (comm hh h.1 hf) (comm hh h.2.1 hg)

private def plus (V : M5) := V 4 4 + w * V 4 3
private def minus (V : M5) := V 4 4 - w * V 4 3

set_option maxHeartbeats 1000000 in
private theorem signs {V : M5} (h : Isometry V) :
    V 0 0 ^ 2 = 1 ∧ V 1 1 ^ 2 = 1 ∧ V 2 2 ^ 2 = 1 ∧
      plus V ^ 2 = 1 ∧ minus V ^ 2 = 1 := by
  obtain ⟨e,f,g⟩ := h
  have he := isometry_shape (V := V) ⟨e,f,g⟩
  rw [he] at e f g
  have h₀ := congrArg (fun M : M5 => M 0 0) e
  have h₁ := congrArg (fun M : M5 => M 1 1) e
  have h₂ := congrArg (fun M : M5 => M 2 2) e
  have h₃ := congrArg (fun M : M5 => M 3 3) f
  have h₄ := congrArg (fun M : M5 => M 3 3) g
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply]
    at h₀ h₁ h₂ h₃ h₄
  norm_num [shape, H₁, H₂, H₃] at h₀ h₁ h₂ h₃ h₄
  refine ⟨by linear_combination h₀, by linear_combination h₁ / 4,
    by linear_combination h₂, ?_, ?_⟩
  · unfold plus
    linear_combination -h₄ - w * h₃ + (V 4 3)^2 * w_sq
  · unfold minus
    linear_combination -h₄ + w * h₃ + (V 4 3)^2 * w_sq

abbrev Signs := Bool × Bool × Bool × Bool

def kernelLabel (V : M5) : Signs :=
  (decide (V 1 1 = V 0 0), decide (V 2 2 = V 0 0),
    decide (plus V = V 0 0), decide (minus V = V 0 0))

theorem scalar_of_kernelLabel_eq {A B : M5} (hA : Isometry A) (hB : Isometry B)
    (h : kernelLabel A = kernelLabel B) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  obtain ⟨ha, ha₁, ha₂, hap, ham⟩ := signs hA
  obtain ⟨hb, hb₁, hb₂, hbp, hbm⟩ := signs hB
  let c := A 0 0 / B 0 0
  have ha0 : A 0 0 ≠ 0 := by intro hz; norm_num [hz] at ha
  have hb0 : B 0 0 ≠ 0 := by intro hz; norm_num [hz] at hb
  have hc : A 0 0 = c * B 0 0 := (div_mul_cancel₀ _ hb0).symm
  have hs {x y : ℂ} (hx : x^2 = 1) (hy : y^2 = 1) (he : x = A 0 0 ↔ y = B 0 0) :
      x = c * y := by
    by_cases h : x = A 0 0
    · rw [h, he.mp h]; exact hc
    · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans ha.symm)).resolve_left h,
          (sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hb.symm)).resolve_left (mt he.mpr h), mul_neg]
      exact congrArg Neg.neg hc
  simp only [kernelLabel, Prod.mk.injEq, decide_eq_decide] at h
  have h₁ := hs ha₁ hb₁ h.1
  have h₂ := hs ha₂ hb₂ h.2.1
  have hp := hs hap hbp h.2.2.1
  have hm := hs ham hbm h.2.2.2
  unfold plus at hp
  unfold minus at hm
  have h₃ : A 4 3 = c * B 4 3 := by
    apply mul_left_cancel₀ (show w ≠ 0 by intro h; have := w_sq; norm_num [h] at this)
    linear_combination (hp-hm)/2
  have h₄ : A 4 4 = c * B 4 4 := by linear_combination (hp+hm)/2
  refine ⟨c, div_ne_zero ha0 hb0, ?_⟩
  rw [isometry_shape hA, isometry_shape hB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shape,hc,h₁,h₂,h₃,h₄]
  ring

end
end Paper60.Row40
