import Paper60.OpusBases.X42.Net

/-! # The common projective kernel has at most four elements

An isometry of all three quadrics preserves `H₁ + 2H₃ = diag(−3, −9, 3, 6, 3)` and `H₁`, so it
commutes with `9 (H₁ + 2H₃)⁻¹ H₁ = diag(−9, 7, 3, 0, 9)`. The eigenvalues are distinct, so the
isometry is diagonal, and then `H₁, H₂, H₃` force `diag(a, b, b, c, a)` with `a² = b² = c² = 1`.
-/

namespace Paper60.OpusBases.X42
open Matrix
noncomputable section

def Isometry (V : M5) : Prop :=
  Vᵀ * H₁ * V = H₁ ∧ Vᵀ * H₂ * V = H₂ ∧ Vᵀ * H₃ * V = H₃

private def dH : Fin 5 → ℂ := ![-3, -9, 3, 6, 3]
private def dT : Fin 5 → ℂ := ![-9, 7, 3, 0, 9]

private theorem HH_eq : H₁ + (2 : ℂ) • H₃ = diagonal dH := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H₁, H₃, dH]

private theorem HH_mul : diagonal dH * diagonal dT = (9 : ℂ) • H₁ := by
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H₁, dH, dT]

private theorem comm {V T W K : M5} {c : ℂ} (hd : K.det ≠ 0)
    (hv : Vᵀ * K * V = K) (ht : Vᵀ * W * V = W)
    (hw : K * T = c • W) : T * V = V * T := by
  have hinv : V.det ≠ 0 := by
    have e := congrArg Matrix.det hv
    rw [Matrix.det_mul] at e
    intro hz
    exact hd (by rw [← e, hz, mul_zero])
  have hi : IsUnit (Vᵀ * K) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hinv hd))
  apply hi.mul_right_inj.mp
  calc
    _ = c • (Vᵀ * W * V) := by
      rw [← mul_assoc, mul_assoc Vᵀ, hw, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [ht, ← mul_assoc, hv, hw]

private theorem diag_form (v : Fin 5 → ℂ) (K : M5) (i j : Fin 5) :
    ((diagonal v)ᵀ * K * diagonal v) i j = v i * K i j * v j := by
  simp [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- An isometry of the net is diagonal. -/
theorem isometry_diagonal {V : M5} (h : Isometry V) : V = diagonal (fun i => V i i) := by
  have hK : Vᵀ * diagonal dH * V = diagonal dH := by
    rw [← HH_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.1, h.2.2]
  have hd : (diagonal dH).det ≠ 0 := by
    rw [det_diagonal]
    simp [Fin.prod_univ_five, dH]
  have hc := comm hd hK h.1 HH_mul
  have he (i j : Fin 5) : dT i * V i j = V i j * dT j := by
    have := congrArg (fun M : M5 => M i j) hc
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
  have hne : ∀ i j : Fin 5, i ≠ j → dT i ≠ dT j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [dT]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [diagonal_apply_ne _ hij]
    have e : V i j * (dT i - dT j) = 0 := by linear_combination he i j
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (hne i j hij))

theorem isometry_entries {V : M5} (h : Isometry V) :
    V 0 0 ^ 2 = 1 ∧ V 1 1 ^ 2 = 1 ∧ V 3 3 ^ 2 = 1 ∧ V 1 1 = V 2 2 ∧ V 0 0 = V 4 4 := by
  have hV := isometry_diagonal h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [hV] at h₁ h₂ h₃
  have e00 := congrArg (fun M : M5 => M 0 0) h₁
  have e11 := congrArg (fun M : M5 => M 1 1) h₁
  have e33 := congrArg (fun M : M5 => M 3 3) h₃
  have e04 := congrArg (fun M : M5 => M 0 4) h₂
  have e12 := congrArg (fun M : M5 => M 1 2) h₂
  simp only [diag_form] at e00 e11 e33 e04 e12
  norm_num [H₁, H₂, H₃] at e00 e11 e33 e04 e12
  have s0 : V 0 0 ^ 2 = 1 := by linear_combination e00 / 3
  have s1 : V 1 1 ^ 2 = 1 := by linear_combination e11 / 7
  refine ⟨s0, s1, by linear_combination e33 / 3, ?_, ?_⟩
  · linear_combination V 2 2 * s1 - V 1 1 * e12
  · linear_combination V 4 4 * s0 - V 0 0 * e04

def kernelLabel (V : M5) : Bool × Bool := by
  classical exact (decide (V 1 1 = V 0 0), decide (V 3 3 = V 0 0))

theorem scalar_of_kernelLabel_eq {A B : M5} (hA : Isometry A) (hB : Isometry B)
    (h : kernelLabel A = kernelLabel B) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  obtain ⟨a0, a1, a3, a2, a4⟩ := isometry_entries hA
  obtain ⟨b0, b1, b3, b2, b4⟩ := isometry_entries hB
  have h₁ : A 1 1 = A 0 0 ↔ B 1 1 = B 0 0 := by
    simpa [kernelLabel] using congrArg Prod.fst h
  have h₃ : A 3 3 = A 0 0 ↔ B 3 3 = B 0 0 := by
    simpa [kernelLabel] using congrArg Prod.snd h
  have hb0 : B 0 0 ≠ 0 := by intro hz; norm_num [hz] at b0
  have ha0 : A 0 0 ≠ 0 := by intro hz; norm_num [hz] at a0
  let c := A 0 0 / B 0 0
  have hc : A 0 0 = c * B 0 0 := (div_mul_cancel₀ _ hb0).symm
  have hsq {x y : ℂ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) : x = y ∨ x = -y :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm)
  have hentry {i : Fin 5} (hai : A i i ^ 2 = 1) (hbi : B i i ^ 2 = 1)
      (hi : A i i = A 0 0 ↔ B i i = B 0 0) : A i i = c * B i i := by
    by_cases e : A i i = A 0 0
    · rw [e, hi.mp e]
      exact hc
    · rw [(hsq hai a0).resolve_left e, (hsq hbi b0).resolve_left (mt hi.mpr e), hc]
      ring
  have e1 := hentry a1 b1 h₁
  have e3 := hentry a3 b3 h₃
  refine ⟨c, div_ne_zero ha0 hb0, ?_⟩
  rw [isometry_diagonal hA, isometry_diagonal hB]
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simpa using hc
    · simpa using e1
    · simp only [diagonal_apply_eq]
      simpa [← a2, ← b2] using e1
    · simpa using e3
    · simp only [diagonal_apply_eq]
      simpa [← a4, ← b4] using hc
  · simp [diagonal_apply_ne _ hij]

end
end Paper60.OpusBases.X42
