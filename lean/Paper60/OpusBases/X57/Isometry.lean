import Paper60.OpusBases.X57.Centralizer

/-! # Isometries of the net and the block decomposition

* `isometry_shape`: a matrix `V` with `Vᵀ Hᵢ V = Hᵢ` for the three Hessians commutes with
  `H₁⁻¹H₂` and `H₁⁻¹H₃`, so `V = diag(a, a, a, d, d)` (`centralizer_shape`) with `a² = d² = 1`.
* `commute_iota`: let `ι = diag(1, 1, 1, −1, −1)`, which fixes every member of the net. If
  `Aᵀ (net t) A = net (Bt)` for all `t`, then `Aι A⁻¹` is an isometry of the net with trace
  `tr ι = 1`, so it is `ι`. Hence `A` commutes with `ι`, i.e. `A` preserves the blocks
  `⟨e₀, e₁, e₂⟩` and `⟨e₃, e₄⟩` (`block_zero`). -/

namespace Paper60.OpusBases.X57
open Matrix
set_option autoImplicit false

/-- `V` preserves the three Hessians. -/
def Isometry (V : Row30.M5) : Prop :=
  Vᵀ * H₁ * V = H₁ ∧ Vᵀ * H₂ * V = H₂ ∧ Vᵀ * H₃ * V = H₃

theorem H₁_det : H₁.det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Fin.succAbove, Fin.predAbove, H₁]

private theorem comm {V T W : Row30.M5} {c : ℂ}
    (hv : Vᵀ * H₁ * V = H₁) (ht : Vᵀ * W * V = W) (hw : H₁ * T = c • W) : T * V = V * T := by
  have hinv : V.det ≠ 0 := by
    have e := congrArg Matrix.det hv
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
    intro hz
    exact H₁_det (by rw [← e, hz]; ring)
  have hi : IsUnit (Vᵀ * H₁) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hinv H₁_det))
  apply hi.mul_right_inj.mp
  calc
    _ = c • (Vᵀ * W * V) := by
      rw [← mul_assoc, mul_assoc Vᵀ, hw, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [ht, ← mul_assoc, hv, hw]

/-- **Isometries of the net** are `diag(a, a, a, d, d)` with `a² = d² = 1`. -/
theorem isometry_shape {V : Row30.M5} (h : Isometry V) :
    V = shape (V 0 0) (V 3 3) ∧ V 0 0 ^ 2 = 1 ∧ V 3 3 ^ 2 = 1 := by
  have hs := centralizer_shape V (comm h.1 h.2.1 H₁_mul_F) (comm h.1 h.2.2 H₁_mul_G)
  have e := h.1
  rw [hs] at e
  have e₀ := congrArg (fun M : Row30.M5 => M 0 0) e
  have e₃ := congrArg (fun M : Row30.M5 => M 3 3) e
  simp [shape, H₁, Matrix.mul_apply, Fin.sum_univ_succ] at e₀ e₃
  exact ⟨hs, by linear_combination e₀ / 24, by linear_combination e₃ / 34⟩

theorem isometry_of_net {V : Row30.M5} (h : ∀ t : Row30.V3, Vᵀ * net t * V = net t) :
    Isometry V := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [net] using h ![1, 0, 0]
  · simpa [net] using h ![0, 1, 0]
  · simpa [net] using h ![0, 0, 1]

/-- The involution fixing every member of the net. -/
def ι : Row30.M5 := Matrix.diagonal ![1, 1, 1, -1, -1]

theorem iota_net (t : Row30.V3) : ιᵀ * net t * ι = net t := by
  ext i j
  simp only [ι, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [net, H₁, H₂, H₃]

/-- **The blocks are preserved.** -/
theorem commute_iota {A : Row30.M5} (hA : A.det ≠ 0) {B : Row30.M3}
    (h : ∀ t : Row30.V3, Aᵀ * net t * A = net (B *ᵥ t)) : A * ι = ι * A := by
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  set W := A * ι * A⁻¹ with hWdef
  have hW (t : Row30.V3) : Wᵀ * net t * W = net t := by
    calc Wᵀ * net t * W = (A⁻¹)ᵀ * (ιᵀ * (Aᵀ * net t * A) * ι) * A⁻¹ := by
          simp only [W, Matrix.transpose_mul, mul_assoc]
      _ = (A⁻¹)ᵀ * (Aᵀ * net t * A) * A⁻¹ := by rw [h t, iota_net, ← h t]
      _ = (A * A⁻¹)ᵀ * net t * (A * A⁻¹) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = net t := by rw [hAinv, Matrix.transpose_one, one_mul, mul_one]
  obtain ⟨hs, ha, hd⟩ := isometry_shape (isometry_of_net hW)
  have htr : W.trace = ι.trace := by
    rw [hWdef, Matrix.trace_mul_comm, ← mul_assoc, hinvA, one_mul]
  rw [hs] at htr
  simp [shape, ι, Matrix.trace, Fin.sum_univ_succ] at htr
  have ha1 : W 0 0 = 1 := by
    linear_combination (9 * ha + (1 - 3 * W 0 0 + 2 * W 3 3) * htr - 4 * hd) / 6
  have hd1 : W 3 3 = -1 := by linear_combination htr / 2 - 3 * ha1 / 2
  have hWι : W = ι := by
    rw [hs, ha1, hd1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shape, ι]
  calc A * ι = W * A := by simp only [W, mul_assoc, hinvA, mul_one]
    _ = ι * A := by rw [hWι]

/-- The entries of `A` between the two blocks vanish. -/
theorem block_zero {A : Row30.M5} (h : A * ι = ι * A) (i j : Fin 5)
    (hij : (i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)) : A i j = 0 := by
  have e := congrArg (fun M : Row30.M5 => M i j) h
  simp only [ι, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp at e ⊢ <;>
    first | linear_combination e / 2 | linear_combination -e / 2

end Paper60.OpusBases.X57

#print axioms Paper60.OpusBases.X57.isometry_shape
#print axioms Paper60.OpusBases.X57.commute_iota
#print axioms Paper60.OpusBases.X57.block_zero
