import Paper60.OpusBases.X56.Net

/-! # The common projective kernel has at most eight elements

An isometry of all three quadrics preserves `H₁ + H₂ + H₃ = diag(1, 1, −2, −2, −10)` and `H₁`, so
it commutes with `diag(10, −10, 0, 0, −4)`. It is therefore diagonal except for a block on
`y₂, y₃`. The quadrics force `v₀² = v₁² = 1`, `v₄ = v₁`, and a block `[[p, r], [r, p]]` with
`(p + r)² = (p − r)² = 1`: sixteen matrices, eight modulo `±1`.
-/

namespace Paper60.OpusBases.X56
open Matrix
noncomputable section

def Isometry (V : M5) : Prop :=
  Vᵀ * H₁ * V = H₁ ∧ Vᵀ * H₂ * V = H₂ ∧ Vᵀ * H₃ * V = H₃

private def dK : Fin 5 → ℂ := ![1, 1, -2, -2, -10]
private def dT : Fin 5 → ℂ := ![10, -10, 0, 0, -4]

private theorem K_eq : H₁ + H₂ + H₃ = diagonal dK := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H₁, H₂, H₃, dK]

private theorem K_mul : diagonal dK * diagonal dT = (10 : ℂ) • H₁ := by
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H₁, dK, dT]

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

/-- The shape of an isometry. -/
def shape (a b p q r s e : ℂ) : M5 :=
  !![a,0,0,0,0; 0,b,0,0,0; 0,0,p,q,0; 0,0,r,s,0; 0,0,0,0,e]

theorem isometry_shape {V : M5} (h : Isometry V) :
    V = shape (V 0 0) (V 1 1) (V 2 2) (V 2 3) (V 3 2) (V 3 3) (V 4 4) := by
  have hK : Vᵀ * diagonal dK * V = diagonal dK := by
    rw [← K_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, h.1, h.2.1,
      h.2.2]
  have hd : (diagonal dK).det ≠ 0 := by
    rw [det_diagonal]
    simp [Fin.prod_univ_five, dK]
  have hc := comm hd hK h.1 K_mul
  have he (i j : Fin 5) : dT i * V i j = V i j * dT j := by
    have := congrArg (fun M : M5 => M i j) hc
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
  have hz (i j : Fin 5) (hij : dT i ≠ dT j) : V i j = 0 := by
    have e : V i j * (dT i - dT j) = 0 := by linear_combination he i j
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hij)
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [shape, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_two, cons_val_three, cons_val_four, empty_val', cons_val_fin_one,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | rfl | exact hz _ _ (by norm_num [dT])

private theorem entry {V K : M5} (h : Vᵀ * K * V = K) (i j : Fin 5) :
    ∑ k, ∑ l, V k i * K k l * V l j = K i j := by
  have e := congrArg (fun M : M5 => M i j) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at e
  rw [← e, Finset.sum_comm]

theorem isometry_entries {V : M5} (h : Isometry V) :
    V 0 0 ^ 2 = 1 ∧ V 1 1 ^ 2 = 1 ∧ V 4 4 = V 1 1 ∧ (V 2 2 + V 3 2) ^ 2 = 1 ∧
      (V 2 2 - V 3 2) ^ 2 = 1 ∧ V 2 3 = V 3 2 ∧ V 3 3 = V 2 2 := by
  have hs := isometry_shape h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [hs] at h₁ h₂ h₃
  have e00 := entry h₁ 0 0
  have e11 := entry h₁ 1 1
  have e14 := entry h₂ 1 4
  have f22 := entry h₂ 2 2
  have f23 := entry h₂ 2 3
  have g22 := entry h₃ 2 2
  have g23 := entry h₃ 2 3
  simp only [Fin.sum_univ_five, shape, H₁, H₂, H₃, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_two, cons_val_three, cons_val_four, empty_val', cons_val_fin_one] at e00 e11 e14 f22 f23 g22 g23
  norm_num at e00 e11 e14 f22 f23 g22 g23
  set a := V 0 0
  set b := V 1 1
  set p := V 2 2
  set q := V 2 3
  set r := V 3 2
  set s := V 3 3
  set e := V 4 4
  have s0 : a ^ 2 = 1 := by linear_combination e00
  have s1 : b ^ 2 = 1 := by linear_combination e11
  have be : b * e = 1 := by linear_combination e14
  have E1 : (p - r) ^ 2 = 1 := by linear_combination -f22
  have E2 : (p - r) * (q - s) = -1 := by linear_combination -f23
  have E3 : (p + r) ^ 2 = 1 := by linear_combination -g22
  have E4 : (p + r) * (q + s) = 1 := by linear_combination -g23
  have hm : (q - s) + (p - r) = 0 := by linear_combination (-(q - s)) * E1 + (p - r) * E2
  have hp : (q + s) - (p + r) = 0 := by linear_combination (-(q + s)) * E3 + (p + r) * E4
  refine ⟨s0, s1, ?_, E3, E1, ?_, ?_⟩
  · linear_combination -e * s1 + b * be
  · linear_combination (hm + hp) / 2
  · linear_combination (hp - hm) / 2

/-- The kernel label: `v₁`, `p + r` and `p − r` relative to `v₀`. -/
def kernelLabel (V : M5) : Bool × (Bool × Bool) := by
  classical exact (decide (V 1 1 = V 0 0), decide (V 2 2 + V 3 2 = V 0 0),
    decide (V 2 2 - V 3 2 = V 0 0))

private theorem scale {x y x0 y0 c : ℂ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx0 : x0 ^ 2 = 1)
    (hy0 : y0 ^ 2 = 1) (hc : x0 = c * y0) (h : x = x0 ↔ y = y0) : x = c * y := by
  by_cases e : x = x0
  · rw [e, h.mp e]
    exact hc
  · have hx' := (sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hx0.symm)).resolve_left e
    have hy' := (sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hy0.symm)).resolve_left (mt h.mpr e)
    rw [hx', hy', hc]
    ring

theorem scalar_of_kernelLabel_eq {A B : M5} (hA : Isometry A) (hB : Isometry B)
    (h : kernelLabel A = kernelLabel B) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  obtain ⟨a0, a1, a4, ap, am, a23, a33⟩ := isometry_entries hA
  obtain ⟨b0, b1, b4, bp, bm, b23, b33⟩ := isometry_entries hB
  have h₁ : A 1 1 = A 0 0 ↔ B 1 1 = B 0 0 := by
    simpa [kernelLabel] using congrArg Prod.fst h
  have h₂ : A 2 2 + A 3 2 = A 0 0 ↔ B 2 2 + B 3 2 = B 0 0 := by
    simpa [kernelLabel] using congrArg (fun x => x.2.1) h
  have h₃ : A 2 2 - A 3 2 = A 0 0 ↔ B 2 2 - B 3 2 = B 0 0 := by
    simpa [kernelLabel] using congrArg (fun x => x.2.2) h
  have hb0 : B 0 0 ≠ 0 := by intro hz; norm_num [hz] at b0
  have ha0 : A 0 0 ≠ 0 := by intro hz; norm_num [hz] at a0
  let c := A 0 0 / B 0 0
  have hc : A 0 0 = c * B 0 0 := (div_mul_cancel₀ _ hb0).symm
  have e1 := scale a1 b1 a0 b0 hc h₁
  have ep := scale ap bp a0 b0 hc h₂
  have em := scale am bm a0 b0 hc h₃
  have e22 : A 2 2 = c * B 2 2 := by linear_combination (ep + em) / 2
  have e32 : A 3 2 = c * B 3 2 := by linear_combination (ep - em) / 2
  refine ⟨c, div_ne_zero ha0 hb0, ?_⟩
  rw [isometry_shape hA, isometry_shape hB, a4, b4, a23, b23, a33, b33, hc, e1, e22, e32]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shape]

end
end Paper60.OpusBases.X56
