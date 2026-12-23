import Paper60.Row33.Centralizer

/-! # The common projective kernel has at most four elements -/
namespace Paper60.Row33
open Matrix
noncomputable section

def Isometry (V : M5) : Prop :=
  Vᵀ * H₁ * V = H₁ ∧ Vᵀ * H₂ * V = H₂ ∧ Vᵀ * H₃ * V = H₃

private theorem comm {V T W : M5} {c : ℂ}
    (hv : Vᵀ * H₂ * V = H₂) (ht : Vᵀ * W * V = W)
    (hw : H₂ * T = c • W) : T * V = V * T := by
  have hd : H₂.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
      Fin.succAbove, Fin.predAbove, H₂]
  have hinv : V.det ≠ 0 := by
    have e := congrArg Matrix.det hv
    rw [Matrix.det_mul] at e
    intro hz
    exact hd (by rw [← e, hz, mul_zero])
  have hi : IsUnit (Vᵀ * H₂) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hinv hd))
  apply hi.mul_right_inj.mp
  calc
    _ = c • (Vᵀ * W * V) := by
      rw [← mul_assoc, mul_assoc Vᵀ, hw, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [ht, ← mul_assoc, hv, hw]

theorem isometry_shape {V : M5} (h : Isometry V) :
    V = shape (V 0 0) (V 4 3) (V 4 4) := by
  have hf : H₂ * F = (4:ℂ) • H₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H₂,F,H₁,mul_apply,Fin.sum_univ_succ]
  have hg : H₂ * G = (8:ℂ) • H₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H₂,G,H₃,mul_apply,Fin.sum_univ_succ]
  exact centralizer_shape V (comm h.2.1 h.1 hf) (comm h.2.1 h.2.2 hg)

private def w := (IsAlgClosed.exists_pow_nat_eq (-11:ℂ) (n:=2) (by decide)).choose

private theorem wsq : w^2 = -11 :=
  (IsAlgClosed.exists_pow_nat_eq (-11:ℂ) (n:=2) (by decide)).choose_spec

private def phase (V : M5) := if V 4 3 = 0 then V 4 4 else w * V 4 4

private theorem signs {V : M5} (h : Isometry V) :
    V 0 0 ^ 2 = 1 ∧ phase V ^ 2 = 1 ∧ (V 4 3 = 0 ∨ V 4 3 = 2 * V 4 4) := by
  have e := h.2.1
  rw [isometry_shape h] at e
  have h₀ := congrArg (fun M : M5 => M 0 0) e
  have h₁ := congrArg (fun M : M5 => M 3 3) e
  have h₂ := congrArg (fun M : M5 => M 3 4) e
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply] at h₀ h₁ h₂
  norm_num [shape, H₂] at h₀ h₁ h₂
  have he : V 4 3 * (V 4 3 - 2*V 4 4) = 0 := by linear_combination (h₁-h₂)/3
  have hu := (mul_eq_zero.mp he).imp_right sub_eq_zero.mp
  refine ⟨by linear_combination h₀, ?_, hu⟩
  unfold phase
  split
  · rename_i h
    rw [h] at h₁
    linear_combination -h₁
  · rename_i h
    rw [mul_pow, wsq]
    rw [hu.resolve_left h] at h₁
    linear_combination -h₁

def kernelLabel (V : M5) : Bool × Bool :=
  (decide (V 4 3 = 0), decide (phase V = V 0 0))

theorem scalar_of_kernelLabel_eq {A B : M5} (hA : Isometry A) (hB : Isometry B)
    (h : kernelLabel A = kernelLabel B) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  obtain ⟨ha,hp,hu⟩ := signs hA
  obtain ⟨hb,hq,hv⟩ := signs hB
  have h₁ : A 4 3 = 0 ↔ B 4 3 = 0 := by
    simpa [kernelLabel] using congrArg Prod.fst h
  have h₂ : phase A = A 0 0 ↔ phase B = B 0 0 := by
    simpa [kernelLabel] using congrArg Prod.snd h
  let c := A 0 0 / B 0 0
  have ha0 : A 0 0 ≠ 0 := by intro hz; norm_num [hz] at ha
  have hb0 : B 0 0 ≠ 0 := by intro hz; norm_num [hz] at hb
  have hc : A 0 0 = c * B 0 0 := (div_mul_cancel₀ _ hb0).symm
  have hphase : phase A = c * phase B := by
    by_cases h : phase A = A 0 0
    · rw [h, h₂.mp h]; exact hc
    · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (hp.trans ha.symm)).resolve_left h,
          (sq_eq_sq_iff_eq_or_eq_neg.mp (hq.trans hb.symm)).resolve_left (mt h₂.mpr h), mul_neg]
      exact congrArg Neg.neg hc
  have h4 : A 4 4 = c * B 4 4 := by
    unfold phase at hphase
    by_cases h : A 4 3 = 0
    · simpa [h,h₁.mp h] using hphase
    · rw [ite_eq_right h, ite_eq_right (mt h₁.mpr h), mul_left_comm] at hphase
      exact mul_left_cancel₀ (show w ≠ 0 by intro h; have := wsq; norm_num [h] at this) hphase
  have h3 : A 4 3 = c * B 4 3 := by
    by_cases h : A 4 3 = 0
    · rw [h,h₁.mp h,mul_zero]
    · rw [hu.resolve_left h,hv.resolve_left (mt h₁.mpr h),h4]; ring
  refine ⟨c, div_ne_zero ha0 hb0, ?_⟩
  rw [isometry_shape hA, isometry_shape hB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shape,hc,h4,h3] <;> ring

end
end Paper60.Row33
