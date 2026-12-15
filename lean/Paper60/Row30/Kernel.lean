import Paper60.Row30.Net

/-! # The projective kernel of the level-30 net

The first two Hessians are simultaneously diagonal in the basis below. The
five eigenvalues of the second form relative to the first are distinct, so a
common isometry is diagonal in this basis. The third Hessian couples the last
two diagonal signs. After removing the overall sign, three signs determine the
projectivity.
-/

namespace Paper60.Row30
open Matrix
set_option autoImplicit false

/-- A common isometry of the three Hessians. -/
def Isometry (A : M5) : Prop :=
  A.transpose * H₁ * A = H₁ ∧ A.transpose * H₂ * A = H₂ ∧ A.transpose * H₃ * A = H₃

private noncomputable def P (s t : ℂ) : M5 :=
  !![1, -s-1, s-1, 3, 3;
     0, -s-1, s-1, t, -t;
     1, s+3, 3-s, 1+t, 1-t;
    -1, -s-1, s-1, 1, 1;
     1, 2,    2,   1, 1]

private noncomputable def weights (s t : ℂ) : Fin 5 → ℂ :=
  ![4, -16*s-40, 16*s-40, 8*t+8, 8-8*t]

private noncomputable def eigenvalues (s t : ℂ) : Fin 5 → ℂ :=
  ![-1, (1-s)/2, (1+s)/2, (1-t)/3, (1+t)/3]

set_option maxHeartbeats 1500000 in
private theorem P_H₁ (s t : ℂ) (hs : s ^ 2 = 5) (ht : t ^ 2 = -2) :
    (P s t).transpose * H₁ * P s t = diagonal (weights s t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, H₁, weights, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [hs, ht] <;> ring

set_option maxHeartbeats 1500000 in
private theorem P_H₂ (s t : ℂ) (hs : s ^ 2 = 5) (ht : t ^ 2 = -2) :
    (P s t).transpose * H₂ * P s t = diagonal (weights s t) * diagonal (eigenvalues s t) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, H₂, weights, eigenvalues, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [hs, ht] <;> ring

private theorem P_H₃_entry (s t : ℂ) : ((P s t).transpose * H₃ * P s t) 3 4 = 4 := by
  norm_num [P, H₃, Matrix.mul_apply, Fin.sum_univ_succ]

private noncomputable def s : ℂ := (Real.sqrt 5 : ℝ)
private noncomputable def t : ℂ := (Real.sqrt 2 : ℝ) * Complex.I

private theorem s_sq : s ^ 2 = 5 := by
  rw [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem t_sq : t ^ 2 = -2 := by
  rw [t, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]
  norm_num

private noncomputable def basis : M5 := P s t
private noncomputable def d : Fin 5 → ℂ := weights s t
private noncomputable def eig : Fin 5 → ℂ := eigenvalues s t
private noncomputable def D : M5 := diagonal d
private noncomputable def Λ : M5 := diagonal eig

private theorem d_ne (i : Fin 5) : d i ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    norm_num [d, weights, s, t, Complex.mul_re, Complex.mul_im] at hre <;>
    nlinarith

private theorem eigenvalues_injective : Function.Injective eig := by
  intro i j h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso
  all_goals
    norm_num [eig, eigenvalues, s, t, Complex.div_ofNat_re, Complex.mul_re] at hre
  all_goals
    norm_num [eig, eigenvalues, s, t, Complex.div_ofNat_im, Complex.mul_im] at him
  all_goals nlinarith

private theorem basis_H₁ : basis.transpose * H₁ * basis = D := P_H₁ s t s_sq t_sq
private theorem basis_H₂ : basis.transpose * H₂ * basis = D * Λ := P_H₂ s t s_sq t_sq
private theorem basis_H₃_entry : (basis.transpose * H₃ * basis) 3 4 = 4 := P_H₃_entry s t

private noncomputable def Dinv : M5 := diagonal (fun i => (d i)⁻¹)

private theorem Dinv_D : Dinv * D = 1 := by
  have h : (fun i => (d i)⁻¹ * d i) = (1 : Fin 5 → ℂ) :=
    funext fun i => inv_mul_cancel₀ (d_ne i)
  rw [Dinv, D, diagonal_mul_diagonal, h]
  exact diagonal_one

private theorem D_Dinv : D * Dinv = 1 := mul_eq_one_comm.mp Dinv_D

private noncomputable def basisInv : M5 := Dinv * basis.transpose * H₁

private theorem basisInv_basis : basisInv * basis = 1 := by
  calc
    basisInv * basis = Dinv * (basis.transpose * H₁ * basis) := by
      simp only [basisInv, mul_assoc]
    _ = 1 := by rw [basis_H₁, Dinv_D]

private theorem basis_basisInv : basis * basisInv = 1 := mul_eq_one_comm.mp basisInv_basis

private noncomputable def inBasis (A : M5) : M5 := basisInv * A * basis

private theorem basis_mul_inBasis (A : M5) : basis * inBasis A = A * basis := by
  rw [inBasis, ← mul_assoc, ← mul_assoc, basis_basisInv, one_mul]

private theorem inBasis_isometry {A H : M5} (h : A.transpose * H * A = H) :
    (inBasis A).transpose * (basis.transpose * H * basis) * inBasis A =
      basis.transpose * H * basis := by
  calc
    _ = (basis * inBasis A).transpose * H * (basis * inBasis A) := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = basis.transpose * (A.transpose * H * A) * basis := by
      simp only [basis_mul_inBasis, Matrix.transpose_mul, mul_assoc]
    _ = _ := by rw [h]

private theorem inBasis_commutes {A : M5} (hA : Isometry A) :
    Λ * inBasis A = inBasis A * Λ := by
  let B := inBasis A
  have hD : B.transpose * D * B = D := by
    simpa only [basis_H₁] using (inBasis_isometry hA.1)
  have hE : B.transpose * (D * Λ) * B = D * Λ := by
    simpa only [basis_H₂] using (inBasis_isometry hA.2.1)
  have hLeft : (B.transpose * D) * (B * Dinv) = 1 := by
    rw [← mul_assoc, hD, D_Dinv]
  have hRight : (B * Dinv) * (B.transpose * D) = 1 := mul_eq_one_comm.mp hLeft
  calc
    Λ * B = (B * Dinv) * ((B.transpose * D) * (Λ * B)) := by
      rw [← mul_assoc, hRight, one_mul]
    _ = (B * Dinv) * (D * Λ) := by
      rw [← hE]
      simp only [mul_assoc]
    _ = B * Λ := by rw [mul_assoc, ← mul_assoc Dinv, Dinv_D, one_mul]

private noncomputable def signs (A : M5) (i : Fin 5) : ℂ := inBasis A i i

private theorem inBasis_diagonal {A : M5} (hA : Isometry A) :
    inBasis A = diagonal (signs A) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [signs]
  rw [diagonal_apply_ne _ hij]
  have h := congrArg (fun M : M5 => M i j) (inBasis_commutes hA)
  change (diagonal eig * inBasis A) i j = (inBasis A * diagonal eig) i j at h
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hzero : (eig i - eig j) * inBasis A i j = 0 := by linear_combination h
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (fun h => hij (eigenvalues_injective h)))

private theorem signs_sq {A : M5} (hA : Isometry A) (i : Fin 5) : signs A i ^ 2 = 1 := by
  have h := inBasis_isometry hA.1
  rw [basis_H₁, inBasis_diagonal hA] at h
  have hi := congrArg (fun M : M5 => M i i) h
  change ((diagonal (signs A)).transpose * D * diagonal (signs A)) i i = D i i at hi
  simp only [D, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at hi
  apply mul_right_cancel₀ (d_ne i)
  linear_combination hi

private theorem signs_last {A : M5} (hA : Isometry A) : signs A 4 = signs A 3 := by
  have h := inBasis_isometry hA.2.2
  rw [inBasis_diagonal hA] at h
  have h₃ := congrArg (fun M : M5 => M 3 4) h
  change ((diagonal (signs A)).transpose * (basis.transpose * H₃ * basis) *
    diagonal (signs A)) 3 4 = (basis.transpose * H₃ * basis) 3 4 at h₃
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    basis_H₃_entry] at h₃
  have hmul : signs A 3 * signs A 4 = 1 := by linear_combination (1/4 : ℂ) * h₃
  calc
    signs A 4 = signs A 3 ^ 2 * signs A 4 := by rw [signs_sq hA, one_mul]
    _ = signs A 3 := by rw [pow_two, mul_assoc, hmul, mul_one]

private noncomputable def signCode (z : ℂ) : Bool := by
  classical
  exact decide (z = 1)

private theorem eq_of_signCode_eq {x y : ℂ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : signCode x = signCode y) : x = y := by
  have hx' : x = 1 ∨ x = -1 := sq_eq_one_iff.mp hx
  have hy' : y = 1 ∨ y = -1 := sq_eq_one_iff.mp hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> first | rfl | norm_num [signCode] at h

/-- The three signs in the projective class of a common isometry. -/
noncomputable def kernelLabel (A : M5) : Fin 3 → Bool := fun i =>
  signCode (signs A 0 * signs A i.castSucc.succ)

/-- Two common isometries with the same label define the same projectivity. -/
theorem scalar_of_kernelLabel_eq {A B : M5} (hA : Isometry A) (hB : Isometry B)
    (h : kernelLabel A = kernelLabel B) : ∃ u : ℂ, u ≠ 0 ∧ A = u • B := by
  have hLabel (i : Fin 3) : signs A 0 * signs A i.castSucc.succ =
      signs B 0 * signs B i.castSucc.succ := by
    apply eq_of_signCode_eq
    · rw [mul_pow, signs_sq hA, signs_sq hA, one_mul]
    · rw [mul_pow, signs_sq hB, signs_sq hB, one_mul]
    · exact congrFun h i
  have hRelative (i : Fin 5) : signs A 0 * signs A i = signs B 0 * signs B i := by
    fin_cases i
    · change signs A 0 * signs A 0 = signs B 0 * signs B 0
      rw [← pow_two, ← pow_two, signs_sq hA, signs_sq hB]
    · exact hLabel 0
    · exact hLabel 1
    · exact hLabel 2
    · change signs A 0 * signs A 4 = signs B 0 * signs B 4
      rw [signs_last hA, signs_last hB]
      exact hLabel 2
  let u := signs A 0 * signs B 0
  have hu : u ^ 2 = 1 := by
    change (signs A 0 * signs B 0) ^ 2 = 1
    rw [mul_pow, signs_sq hA, signs_sq hB, one_mul]
  have hu_ne : u ≠ 0 := by
    intro hzero
    norm_num [hzero] at hu
  have hSign (i : Fin 5) : signs A i = u * signs B i := by
    dsimp only [u]
    linear_combination signs A 0 * hRelative i - signs A i * signs_sq hA 0
  have hBasis : inBasis A = u • inBasis B := by
    rw [inBasis_diagonal hA, inBasis_diagonal hB]
    ext i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul] using hSign i
    · simp [Matrix.diagonal_apply_ne _ hij]
  refine ⟨u, hu_ne, ?_⟩
  calc
    A = basis * inBasis A * basisInv := by
      rw [basis_mul_inBasis, mul_assoc, basis_basisInv, mul_one]
    _ = u • (basis * inBasis B * basisInv) := by
      rw [hBasis, Matrix.mul_smul, Matrix.smul_mul]
    _ = u • B := by rw [basis_mul_inBasis, mul_assoc, basis_basisInv, mul_one]

end Paper60.Row30
