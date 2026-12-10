import Paper60.Exceptional37Work.ThetaA

/-!
# Lattices `B` and `C`: two further classes in the genus of `A`

Found as iterated `2`-neighbours of `A` (scratch: `ScratchTheta.lean`).  As for `A`, only the Gram
matrices enter: each is even, of determinant `37²` and level `37`, with `2 vᵀGv ≥ 3 |v|²`.
-/

namespace Paper60.Theta37

open Matrix

/-! ### `B` -/

def GB : Matrix (Fin 4) (Fin 4) ℤ := !![4, 1, -1, 1; 1, 14, 2, 4; -1, 2, 6, -3; 1, 4, -3, 8]

theorem GB_symm : GB.IsSymm := by decide

def adjB : Matrix (Fin 4) (Fin 4) ℤ :=
  !![370, -37, 74, 0; -37, 148, -111, -111; 74, -111, 370, 185; 0, -111, 185, 296]

def MB : Matrix (Fin 4) (Fin 4) ℤ := !![10, -1, 2, 0; -1, 4, -3, -3; 2, -3, 10, 5; 0, -3, 5, 8]

def qB (v : Fin 4 → ℤ) : ℤ :=
  4 * v 0 ^ 2 + 14 * v 1 ^ 2 + 6 * v 2 ^ 2 + 8 * v 3 ^ 2
    + 2 * v 0 * v 1 - 2 * v 0 * v 2 + 2 * v 0 * v 3 + 4 * v 1 * v 2 + 8 * v 1 * v 3
    - 6 * v 2 * v 3

theorem qf_GB (v : Fin 4 → ℤ) : qf GB v = qB v := by
  simp only [qf, GB, vecMul, dotProduct, Fin.sum_univ_four, qB]
  simp
  ring

theorem qB_lower (v : Fin 4 → ℤ) :
    3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ 2 * qB v := by
  unfold qB
  nlinarith [sq_nonneg (5 * v 0 + 2 * v 1 - 2 * v 2 + 2 * v 3),
    sq_nonneg (121 * v 1 + 24 * v 2 + 36 * v 3), sq_nonneg (877 * v 2 - 802 * v 3),
    sq_nonneg (v 3)]

theorem qB_pos (v : Fin 4 → ℤ) (hv : v ≠ 0) : 0 < qf GB v := by
  rw [qf_GB]
  have h := qB_lower v
  have : 1 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hc
    apply hv
    funext i
    have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2); have h3 := sq_nonneg (v 3)
    fin_cases i <;> simp <;> nlinarith
  linarith

def tblB : Fin 26 → ℕ := ![1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20, 12, 16, 16, 18, 8, 26, 12,
  28, 22, 24, 12, 40, 24]

set_option maxRecDepth 100000 in
theorem countB : ∀ m : Fin 26, (box.filter fun v ↦ qB v = 2 * (m : ℤ)).card = tblB m := by
  decide +kernel

theorem dataB : Data GB GB_symm where
  posDef := isPosDef_of GB GB_symm qB_pos
  even := isEven_of GB GB_symm (by decide)
  level := level_eq_37 GB GB_symm adjB (by decide) (by decide) MB
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide) 0 (by decide)
  det := by decide

theorem thetaB_coeff (m : Fin 26) :
    (UpperHalfPlane.qExpansion 1 (thetaForm dataB)).coeff m = (tblB m : ℂ) := by
  rw [thetaForm_coeff]
  have h := representationNumber_eq GB GB_symm (2 * (m : ℤ)) box (fun v hv ↦
    mem_box_of qB_lower v (by rw [← qf_GB, hv]; omega))
  have hc : ((2 * (m : ℤ) : ℤ) : ℚ) = 2 * ((m : ℕ) : ℚ) := by push_cast; ring
  rw [hc] at h
  have hf : (box.filter fun v ↦ qf GB v = 2 * (m : ℤ)) = box.filter fun v ↦ qB v = 2 * (m : ℤ) :=
    Finset.filter_congr fun v _ ↦ by rw [qf_GB]
  rw [h, hf, countB m]

/-! ### `C` -/

def GC : Matrix (Fin 4) (Fin 4) ℤ := !![4, 0, 1, -1; 0, 20, 2, 1; 1, 2, 6, -2; -1, 1, -2, 4]

theorem GC_symm : GC.IsSymm := by decide

def adjC : Matrix (Fin 4) (Fin 4) ℤ :=
  !![370, 0, -37, 74; 0, 74, -37, -37; -37, -37, 296, 148; 74, -37, 148, 444]

def MC : Matrix (Fin 4) (Fin 4) ℤ := !![10, 0, -1, 2; 0, 2, -1, -1; -1, -1, 8, 4; 2, -1, 4, 12]

def qC (v : Fin 4 → ℤ) : ℤ :=
  4 * v 0 ^ 2 + 20 * v 1 ^ 2 + 6 * v 2 ^ 2 + 4 * v 3 ^ 2
    + 2 * v 0 * v 2 - 2 * v 0 * v 3 + 4 * v 1 * v 2 + 2 * v 1 * v 3 - 4 * v 2 * v 3

theorem qf_GC (v : Fin 4 → ℤ) : qf GC v = qC v := by
  simp only [qf, GC, vecMul, dotProduct, Fin.sum_univ_four, qC]
  simp
  ring

theorem qC_lower (v : Fin 4 → ℤ) :
    3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ 2 * qC v := by
  unfold qC
  nlinarith [sq_nonneg (5 * v 0 + 2 * v 2 - 2 * v 3), sq_nonneg (37 * v 1 + 4 * v 2 + 2 * v 3),
    sq_nonneg (1437 * v 2 - 632 * v 3), sq_nonneg (v 3)]

theorem qC_pos (v : Fin 4 → ℤ) (hv : v ≠ 0) : 0 < qf GC v := by
  rw [qf_GC]
  have h := qC_lower v
  have : 1 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hc
    apply hv
    funext i
    have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2); have h3 := sq_nonneg (v 3)
    fin_cases i <;> simp <;> nlinarith
  linarith

def tblC : Fin 26 → ℕ := ![1, 0, 4, 6, 2, 6, 2, 6, 10, 2, 8, 14, 24, 10, 14, 10, 26, 14, 38, 14,
  32, 18, 14, 16, 40, 20]

set_option maxRecDepth 100000 in
theorem countC : ∀ m : Fin 26, (box.filter fun v ↦ qC v = 2 * (m : ℤ)).card = tblC m := by
  decide +kernel

theorem dataC : Data GC GC_symm where
  posDef := isPosDef_of GC GC_symm qC_pos
  even := isEven_of GC GC_symm (by decide)
  level := level_eq_37 GC GC_symm adjC (by decide) (by decide) MC
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide) 0 (by decide)
  det := by decide

theorem thetaC_coeff (m : Fin 26) :
    (UpperHalfPlane.qExpansion 1 (thetaForm dataC)).coeff m = (tblC m : ℂ) := by
  rw [thetaForm_coeff]
  have h := representationNumber_eq GC GC_symm (2 * (m : ℤ)) box (fun v hv ↦
    mem_box_of qC_lower v (by rw [← qf_GC, hv]; omega))
  have hc : ((2 * (m : ℤ) : ℤ) : ℚ) = 2 * ((m : ℕ) : ℚ) := by push_cast; ring
  rw [hc] at h
  have hf : (box.filter fun v ↦ qf GC v = 2 * (m : ℤ)) = box.filter fun v ↦ qC v = 2 * (m : ℤ) :=
    Finset.filter_congr fun v _ ↦ by rw [qf_GC]
  rw [h, hf, countC m]

end Paper60.Theta37

#print axioms Paper60.Theta37.thetaB_coeff
#print axioms Paper60.Theta37.thetaC_coeff
