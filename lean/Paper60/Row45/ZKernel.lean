import Paper60.Row45.ZDisc

/-! # The common projective kernel of the level-45 net has at most eight elements

Let `N_r = znet e_r` be the three generators and `N = N₀ + N₁ + N₂`, which is `I₃ ⊕ (0 3; 3 0)`.
A simultaneous isometry `V` of the three forms commutes with the three matrices `T_r` satisfying
`N T_r = 3 N_r`. Their common centralizer consists of the matrices `diag(a, b, c, p, p)`. The
isometry conditions give `a² = b² = c² = p² = 1`. Up to the overall sign three signs remain. -/

namespace Paper60.Row45
open Matrix
set_option autoImplicit false

noncomputable section

/-- The three generators of the net. -/
abbrev N₀ : M5 := znet ![1, 0, 0]
abbrev N₁ : M5 := znet ![0, 1, 0]
abbrev N₂ : M5 := znet ![0, 0, 1]

def Isometry (V : M5) : Prop :=
  Vᵀ * N₀ * V = N₀ ∧ Vᵀ * N₁ * V = N₁ ∧ Vᵀ * N₂ * V = N₂

private def Nsum : M5 := !![1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,0,3; 0,0,0,3,0]

private def T₀ : M5 := !![3,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,1,-5; 0,0,0,-1,1]
private def T₁ : M5 := !![0,0,0,0,0; 0,3,0,0,0; 0,0,0,0,0; 0,0,0,1,-5*ω; 0,0,0,-ω^2,1]
private def T₂ : M5 := !![0,0,0,0,0; 0,0,0,0,0; 0,0,3,0,0; 0,0,0,1,-5*ω^2; 0,0,0,-ω,1]

private theorem Nsum_eq : N₀ + N₁ + N₂ = Nsum := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Nsum, net] <;>
    first
    | linear_combination (-1 : ℂ) * ω_sq
    | linear_combination (-5 : ℂ) * ω_sq
    | norm_num

private theorem Nsum_T₀ : Nsum * T₀ = (3 : ℂ) • N₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Nsum, T₀, net, mul_apply, Fin.sum_univ_succ]

private theorem Nsum_T₁ : Nsum * T₁ = (3 : ℂ) • N₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Nsum, T₁, net, mul_apply, Fin.sum_univ_succ]

private theorem Nsum_T₂ : Nsum * T₂ = (3 : ℂ) • N₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Nsum, T₂, net, mul_apply, Fin.sum_univ_succ]

private theorem comm {V T W H : M5} {c : ℂ} (hd : H.det ≠ 0)
    (hv : Vᵀ * H * V = H) (ht : Vᵀ * W * V = W)
    (hw : H * T = c • W) : T * V = V * T := by
  have hinv : V.det ≠ 0 := by
    have e := congrArg Matrix.det hv
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
    intro hz
    exact hd (by rw [← e, hz]; ring)
  have hi : IsUnit (Vᵀ * H) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hinv hd))
  apply hi.mul_right_inj.mp
  calc
    _ = c • (Vᵀ * W * V) := by
      rw [← mul_assoc, mul_assoc Vᵀ, hw, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [ht, ← mul_assoc, hv, hw]

private theorem Nsum_det : Nsum.det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Fin.succAbove, Fin.predAbove, Nsum]

private theorem ω_ne_zero : ω ≠ 0 := by
  intro h
  have := ω_sq
  rw [h] at this
  norm_num at this

private theorem ω_ne_one : ω ≠ 1 := by
  intro h
  have := ω_sq
  rw [h] at this
  norm_num at this

def shape (a b c p : ℂ) : M5 :=
  !![a,0,0,0,0; 0,b,0,0,0; 0,0,c,0,0; 0,0,0,p,0; 0,0,0,0,p]

set_option maxHeartbeats 4000000 in
private theorem centralizer_shape (V : M5) (h₀ : T₀ * V = V * T₀) (h₁ : T₁ * V = V * T₁)
    (h₂ : T₂ * V = V * T₂) : V = shape (V 0 0) (V 1 1) (V 2 2) (V 4 4) := by
  have e (T : M5) (hT : T * V = V * T) (i j : Fin 5) := congrArg (fun M : M5 => M i j) hT
  -- the first three coordinates
  have a01 := e _ h₀ 0 1
  have a02 := e _ h₀ 0 2
  have a10 := e _ h₁ 1 0
  have a12 := e _ h₁ 1 2
  have a20 := e _ h₂ 2 0
  have a21 := e _ h₂ 2 1
  -- mixed blocks
  have b03 := e _ h₁ 0 3
  have b04 := e _ h₁ 0 4
  have b13 := e _ h₀ 1 3
  have b14 := e _ h₀ 1 4
  have b23 := e _ h₀ 2 3
  have b24 := e _ h₀ 2 4
  have c30 := e _ h₁ 3 0
  have c40 := e _ h₁ 4 0
  have c31 := e _ h₀ 3 1
  have c41 := e _ h₀ 4 1
  have c32 := e _ h₀ 3 2
  have c42 := e _ h₀ 4 2
  -- the binary block
  have d33 := e _ h₀ 3 3
  have d34 := e _ h₀ 3 4
  have d33' := e _ h₁ 3 3
  simp [T₀, T₁, T₂, Matrix.mul_apply, Fin.sum_univ_succ] at a01 a02 a10 a12 a20 a21
  simp [T₀, T₁, T₂, Matrix.mul_apply, Fin.sum_univ_succ] at b03 b04 b13 b14 b23 b24
  simp [T₀, T₁, T₂, Matrix.mul_apply, Fin.sum_univ_succ] at c30 c40 c31 c41 c32 c42
  simp [T₀, T₁, T₂, Matrix.mul_apply, Fin.sum_univ_succ] at d33 d34 d33'
  have hω := ω_sq
  have hω3 := ω_cube
  have hv43 : V 4 3 = 0 := by
    have : (5 * ω * (1 - ω)) * V 4 3 = 0 := by linear_combination d33' - ω ^ 2 * d33
    rcases mul_eq_zero.mp this with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · exact ω_ne_zero h''
      · exact ω_ne_one (by linear_combination -h')
    · exact h
  have hv04 : V 0 4 = 0 := by
    have : (4 : ℂ) * V 0 4 = 0 := by linear_combination 5 * ω * b03 + b04 - 5 * V 0 4 * hω3
    simpa using this
  have hv40 : V 4 0 = 0 := by
    have : (4 : ℂ) * V 3 0 = 0 := by linear_combination -c30 - 5 * ω * c40 - 5 * V 3 0 * hω3
    have h30 : V 3 0 = 0 := by simpa using this
    linear_combination c40 + ω ^ 2 * h30
  have hv03 : V 0 3 = 0 := by linear_combination -b03 + ω ^ 2 * hv04
  have hv13 : V 1 3 = 0 := by linear_combination (b13 + b14) / 4
  have hv14 : V 1 4 = 0 := by linear_combination b13 + hv13
  have hv23 : V 2 3 = 0 := by linear_combination (b23 + b24) / 4
  have hv24 : V 2 4 = 0 := by linear_combination b23 + hv23
  have hv30 : V 3 0 = 0 := by linear_combination c30 + 5 * ω * hv40
  have hv41 : V 4 1 = 0 := by linear_combination -(c31 + c41) / 4
  have hv31 : V 3 1 = 0 := by linear_combination -c41 + hv41
  have hv42 : V 4 2 = 0 := by linear_combination -(c32 + c42) / 4
  have hv32 : V 3 2 = 0 := by linear_combination -c42 + hv42
  have hv34 : V 3 4 = 0 := by linear_combination -d33 + 5 * hv43
  have hv33 : V 3 3 = V 4 4 := by linear_combination d34 / 5
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shape, a01, a02, a10, a12, a20, a21, hv03, hv04, hv13, hv14, hv23, hv24, hv30, hv40,
      hv31, hv41, hv32, hv42, hv34, hv43, hv33]

theorem isometry_shape {V : M5} (h : Isometry V) :
    V = shape (V 0 0) (V 1 1) (V 2 2) (V 4 4) := by
  have hN : Vᵀ * Nsum * V = Nsum := by
    rw [← Nsum_eq, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h.1, h.2.1,
      h.2.2]
  exact centralizer_shape V (comm Nsum_det hN h.1 Nsum_T₀) (comm Nsum_det hN h.2.1 Nsum_T₁)
    (comm Nsum_det hN h.2.2 Nsum_T₂)

set_option maxHeartbeats 1000000 in
private theorem signs {V : M5} (h : Isometry V) :
    V 0 0 ^ 2 = 1 ∧ V 1 1 ^ 2 = 1 ∧ V 2 2 ^ 2 = 1 ∧ V 4 4 ^ 2 = 1 := by
  obtain ⟨e, f, g⟩ := h
  have he := isometry_shape (V := V) ⟨e, f, g⟩
  rw [he] at e f g
  have h₀ := congrArg (fun M : M5 => M 0 0) e
  have h₁ := congrArg (fun M : M5 => M 1 1) f
  have h₂ := congrArg (fun M : M5 => M 2 2) g
  have h₃ := congrArg (fun M : M5 => M 3 4) e
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply]
    at h₀ h₁ h₂ h₃
  norm_num [shape, net] at h₀ h₁ h₂ h₃
  exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination h₂,
    by linear_combination h₃⟩

abbrev Signs := Bool × Bool × Bool

def kernelLabel (V : M5) : Signs :=
  (decide (V 1 1 = V 0 0), decide (V 2 2 = V 0 0), decide (V 4 4 = V 0 0))

theorem scalar_of_kernelLabel_eq {A B : M5} (hA : Isometry A) (hB : Isometry B)
    (h : kernelLabel A = kernelLabel B) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  obtain ⟨ha, ha₁, ha₂, ha₄⟩ := signs hA
  obtain ⟨hb, hb₁, hb₂, hb₄⟩ := signs hB
  let c := A 0 0 / B 0 0
  have ha0 : A 0 0 ≠ 0 := by intro hz; norm_num [hz] at ha
  have hb0 : B 0 0 ≠ 0 := by intro hz; norm_num [hz] at hb
  have hc : A 0 0 = c * B 0 0 := (div_mul_cancel₀ _ hb0).symm
  have hs {x y : ℂ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (he : x = A 0 0 ↔ y = B 0 0) :
      x = c * y := by
    by_cases h : x = A 0 0
    · rw [h, he.mp h]; exact hc
    · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans ha.symm)).resolve_left h,
          (sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hb.symm)).resolve_left (mt he.mpr h), mul_neg]
      exact congrArg Neg.neg hc
  simp only [kernelLabel, Prod.mk.injEq, decide_eq_decide] at h
  have h₁ := hs ha₁ hb₁ h.1
  have h₂ := hs ha₂ hb₂ h.2.1
  have h₄ := hs ha₄ hb₄ h.2.2
  refine ⟨c, div_ne_zero ha0 hb0, ?_⟩
  rw [isometry_shape hA, isometry_shape hB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shape, hc, h₁, h₂, h₄]

end
end Paper60.Row45
