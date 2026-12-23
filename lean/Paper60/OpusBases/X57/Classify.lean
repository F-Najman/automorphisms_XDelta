import Paper60.OpusBases.X57.Isometry

/-! # The matrices preserving the net of X₀(57)

Let `A` be invertible with `Aᵀ (net t) A = net (Bt)` for all `t`. By `commute_iota`, `A` is
block diagonal for `⟨e₀, e₁, e₂⟩ ⊕ ⟨e₃, e₄⟩`.

1. `node`: the first block of `H₃` is `8(x₁ − x₂)²`, of rank one. The first block of `net s` has
   rank at most one only for `s₀ = s₁ = 0` (certificate `u₀³ = …`), so `B` fixes the member `H₃`
   up to a scalar.
2. `family`: the second block of `H₃` is `6(x₄² − x₃²)`, so the second block of `A` preserves
   `x₄² − x₃²` up to a scalar: it is `[[α, β], [εβ, εα]]` with `ε = ±1` and `α² ≠ β²`.
3. `s_eq`: the second block of `net t` determines `t`, so `Bt = sFun ε α β t`.
4. `beta_zero`: `det (net t) = 24·c₂(t)·c₃(t)` (`det_net`, the conic and the cubic of the
   discriminant), and `c₂(Bt) = (α² − β²)²c₂(t)`. Comparing `det (net (Bt)) = (det A)² det (net t)`
   at `t = (0, 1, ±1), (1, 0, ±1)` gives `α²β²(α² − β²)³ = 0`, and `α = 0` is excluded at
   `(0, 1, 1), (1, 0, −1)`. So `β = 0`.
5. `classify`: then `α⁻¹A` (`ε = 1`) or `α⁻¹AJ` (`ε = −1`, `J = diag(1, −1, −1, 1, −1)`) is an
   isometry of the net with entry `1` at `(3, 3)`, so `A` is a nonzero multiple of one of the four
   matrices `M k`: `1`, `diag(−1, −1, −1, 1, 1)`, `J`, `diag(−1, 1, 1, 1, −1)`. -/

namespace Paper60.OpusBases.X57
open Matrix
set_option autoImplicit false

noncomputable section

/-- The entries of `A` between the two blocks vanish. -/
def Blk (A : Row30.M5) : Prop :=
  ∀ i j : Fin 5, ((i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)) → A i j = 0

theorem blk_zeros {A : Row30.M5} (hb : Blk A) :
    A 0 3 = 0 ∧ A 0 4 = 0 ∧ A 1 3 = 0 ∧ A 1 4 = 0 ∧ A 2 3 = 0 ∧ A 2 4 = 0 ∧
    A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧ A 4 0 = 0 ∧ A 4 1 = 0 ∧ A 4 2 = 0 :=
  ⟨hb 0 3 (by decide), hb 0 4 (by decide), hb 1 3 (by decide), hb 1 4 (by decide),
    hb 2 3 (by decide), hb 2 4 (by decide), hb 3 0 (by decide), hb 3 1 (by decide),
    hb 3 2 (by decide), hb 4 0 (by decide), hb 4 1 (by decide), hb 4 2 (by decide)⟩

set_option maxHeartbeats 2000000 in
theorem det_blk {A : Row30.M5} (hb : Blk A) :
    A.det = (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) * (A 3 3 * A 4 4 - A 3 4 * A 4 3) := by
  obtain ⟨z03, z04, z13, z14, z23, z24, z30, z31, z32, z40, z41, z42⟩ := blk_zeros hb
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succAbove,
    z03, z04, z13, z14, z23, z24, z30, z31, z32, z40, z41, z42]
  ring

/-- The conic of the discriminant. -/
def c2 (x : Row30.V3) : ℂ := -476 * x 0 ^ 2 + 9 * x 1 ^ 2 - 120 * x 0 * x 2 + 36 * x 2 ^ 2

/-- The nodal cubic of the discriminant. -/
def c3 (x : Row30.V3) : ℂ :=
  1600 * x 0 ^ 3 - 13 * x 0 * x 1 ^ 2 + 576 * x 0 ^ 2 * x 2 + 3 * x 1 ^ 2 * x 2

set_option maxHeartbeats 2000000 in
theorem det_net (t : Row30.V3) : (net t).det = 24 * c2 t * c3 t := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succAbove,
    net, H₁, H₂, H₃, c2, c3]
  ring

/-- **Step 1.** `B` fixes the member `H₃` up to a scalar. -/
theorem node {A : Row30.M5} (hb : Blk A) {s : Row30.V3} (h : Aᵀ * H₃ * A = net s) :
    s 0 = 0 ∧ s 1 = 0 := by
  obtain ⟨z03, z04, z13, z14, z23, z24, z30, z31, z32, z40, z41, z42⟩ := blk_zeros hb
  have e00 := congrArg (fun M : Row30.M5 => M 0 0) h
  have e01 := congrArg (fun M : Row30.M5 => M 0 1) h
  have e02 := congrArg (fun M : Row30.M5 => M 0 2) h
  have e11 := congrArg (fun M : Row30.M5 => M 1 1) h
  have e12 := congrArg (fun M : Row30.M5 => M 1 2) h
  have e22 := congrArg (fun M : Row30.M5 => M 2 2) h
  simp [Matrix.mul_apply, Fin.sum_univ_succ, net, H₁, H₂, H₃, z30, z31, z32, z40, z41,
    z42] at e00 e01 e02 e11 e12 e22
  have E0 : 24 * s 0 - 8 * (A 1 0 - A 2 0) ^ 2 = 0 := by linear_combination -e00
  have E1 : s 1 - 8 * (A 1 0 - A 2 0) * (A 1 1 - A 2 1) = 0 := by linear_combination -e01
  have E2 : -4 * s 1 - 8 * (A 1 0 - A 2 0) * (A 1 2 - A 2 2) = 0 := by linear_combination -e02
  have E3 : 8 * s 2 - 8 * (A 1 1 - A 2 1) ^ 2 = 0 := by linear_combination -e11
  have E4 : -40 * s 0 - 8 * s 2 - 8 * (A 1 1 - A 2 1) * (A 1 2 - A 2 2) = 0 := by
    linear_combination -e12
  have E5 : 8 * s 0 + 8 * s 2 - 8 * (A 1 2 - A 2 2) ^ 2 = 0 := by linear_combination -e22
  have hu : (A 1 0 - A 2 0) ^ 3 = 0 := by
    linear_combination (-1/8 * (A 1 0 - A 2 0)) * E0 +
      (1/16 * (A 1 1 - A 2 1) + 1/16 * (A 1 2 - A 2 2)) * E1 +
      (1/64 * (A 1 1 - A 2 1) + 1/64 * (A 1 2 - A 2 2)) * E2 +
      (-1/16 * (A 1 0 - A 2 0)) * E3 + (-5/64 * (A 1 0 - A 2 0)) * E4 +
      (-1/64 * (A 1 0 - A 2 0)) * E5
  have hu0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hu
  refine ⟨?_, ?_⟩
  · linear_combination E0 / 24 + (A 1 0 - A 2 0) / 3 * hu0
  · linear_combination E1 + 8 * (A 1 1 - A 2 1) * hu0

/-- **Step 2.** The second block of `A` is `[[α, β], [εβ, εα]]`. -/
theorem family {A : Row30.M5} (hb : Blk A) (hdet : A.det ≠ 0) {s : Row30.V3}
    (h : Aᵀ * H₃ * A = net s) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ A 4 3 = ε * A 3 4 ∧ A 4 4 = ε * A 3 3 := by
  obtain ⟨h0, h1⟩ := node hb h
  obtain ⟨z03, z04, z13, z14, z23, z24, z30, z31, z32, z40, z41, z42⟩ := blk_zeros hb
  have e33 := congrArg (fun M : Row30.M5 => M 3 3) h
  have e34 := congrArg (fun M : Row30.M5 => M 3 4) h
  have e44 := congrArg (fun M : Row30.M5 => M 4 4) h
  simp [Matrix.mul_apply, Fin.sum_univ_succ, net, H₁, H₂, H₃, z03, z04, z13, z14, z23,
    z24] at e33 e34 e44
  have hL : A 3 3 * A 4 4 - A 3 4 * A 4 3 ≠ 0 := by
    intro hz
    apply hdet
    rw [det_blk hb, hz, mul_zero]
  have hp : (A 4 3 + A 4 4) ^ 2 = (A 3 3 + A 3 4) ^ 2 := by
    linear_combination (e33 + e44 + 2 * e34) / 6 + 8 * h0 + h1
  have hm : (A 4 3 - A 4 4) ^ 2 = (A 3 3 - A 3 4) ^ 2 := by
    linear_combination (e33 + e44 - 2 * e34) / 6 + 8 * h0 - h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with p | p <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with m | m
  · exact absurd (by linear_combination A 3 3 * (p - m) / 2 - A 3 4 * (p + m) / 2) hL
  · exact ⟨1, Or.inl rfl, by linear_combination (p + m) / 2, by linear_combination (p - m) / 2⟩
  · exact ⟨-1, Or.inr rfl, by linear_combination (p + m) / 2, by linear_combination (p - m) / 2⟩
  · exact absurd (by linear_combination A 3 3 * (p - m) / 2 - A 3 4 * (p + m) / 2) hL

/-- The transformation of the net induced by the second block `[[α, β], [εβ, εα]]`. -/
def sFun (ε α β : ℂ) (t : Row30.V3) : Row30.V3 :=
  ![(α ^ 2 + β ^ 2) * t 0 + ε * α * β / 4 * t 1,
    16 * α * β * t 0 + ε * (α ^ 2 + β ^ 2) * t 1,
    10 / 3 * β ^ 2 * t 0 + 5 / 12 * ε * α * β * t 1 + (α ^ 2 - β ^ 2) * t 2]

/-- **Step 3.** The second block determines the transformation of the net. -/
theorem s_eq {A : Row30.M5} (hb : Blk A) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (h43 : A 4 3 = ε * A 3 4) (h44 : A 4 4 = ε * A 3 3) {t s : Row30.V3}
    (h : Aᵀ * net t * A = net s) : s = sFun ε (A 3 3) (A 3 4) t := by
  obtain ⟨z03, z04, z13, z14, z23, z24, z30, z31, z32, z40, z41, z42⟩ := blk_zeros hb
  have e33 := congrArg (fun M : Row30.M5 => M 3 3) h
  have e34 := congrArg (fun M : Row30.M5 => M 3 4) h
  have e44 := congrArg (fun M : Row30.M5 => M 4 4) h
  simp [Matrix.mul_apply, Fin.sum_univ_succ, net, H₁, H₂, H₃, z03, z04, z13, z14, z23,
    z24, h43, h44] at e33 e34 e44
  funext i
  rcases hε with rfl | rfl <;> fin_cases i <;> simp [sFun] <;>
    first
    | linear_combination (e33 + e44) / 48
    | linear_combination -(e33 + e44) / 48
    | linear_combination e34 / 3
    | linear_combination -e34 / 3
    | linear_combination (34 * e44 - 14 * e33) / 288
    | linear_combination -(34 * e44 - 14 * e33) / 288

theorem c2_sFun {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (α β : ℂ) (t : Row30.V3) :
    c2 (sFun ε α β t) = (α ^ 2 - β ^ 2) ^ 2 * c2 t := by
  rcases hε with rfl | rfl <;> simp [c2, sFun] <;> ring

/-- **Step 4.** `β = 0`. -/
theorem beta_zero {ε α β δ : ℂ} (hε : ε = 1 ∨ ε = -1) (hK : α ^ 2 - β ^ 2 ≠ 0)
    (h : ∀ t : Row30.V3, c2 (sFun ε α β t) * c3 (sFun ε α β t) = δ * (c2 t * c3 t)) :
    β = 0 := by
  have E (t : Row30.V3) (ht : c2 t ≠ 0) :
      (α ^ 2 - β ^ 2) ^ 2 * c3 (sFun ε α β t) = δ * c3 t := by
    apply mul_left_cancel₀ ht
    linear_combination (h t) - c3 (sFun ε α β t) * c2_sFun hε α β t
  have e1 := E ![0, 1, 1] (by norm_num [c2])
  have e2 := E ![0, 1, -1] (by norm_num [c2])
  have e3 := E ![1, 0, 1] (by norm_num [c2])
  have e4 := E ![1, 0, -1] (by norm_num [c2])
  have hK3 : (α ^ 2 - β ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hK
  rcases hε with rfl | rfl <;> simp [c3, sFun] at e1 e2 e3 e4 <;>
  · have hc : α ^ 2 * β ^ 2 * (α ^ 2 - β ^ 2) ^ 3 = 0 := by
      linear_combination (192 * e1 - 192 * e2 - e3 + e4) / 12288
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hK3) with ha | hb
    · have ha0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha
      subst ha0
      have hb10 : β ^ 10 = 0 := by linear_combination -e1 / 15 + e4 / 5120
      exact pow_eq_zero_iff (n := 10) (by norm_num) |>.mp hb10
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb

/-- `J = diag(1, −1, −1, 1, −1)` changes the sign of the middle member of the net. -/
def J : Row30.M5 := Matrix.diagonal ![1, -1, -1, 1, -1]

theorem J_net (t : Row30.V3) : Jᵀ * net t * J = net ![t 0, -t 1, t 2] := by
  ext i j
  simp only [J, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [net, H₁, H₂, H₃]

theorem J_mul_J : J * J = 1 := by
  rw [J, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- The four candidate matrices. -/
def M : Fin 4 → Row30.M5 := ![shape 1 1, shape (-1) 1, shape 1 1 * J, shape (-1) 1 * J]

private theorem shape_of_iso {W : Row30.M5} (h : Isometry W) (h33 : W 3 3 = 1) :
    W = shape 1 1 ∨ W = shape (-1) 1 := by
  obtain ⟨hs, ha, -⟩ := isometry_shape h
  rw [h33] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans (one_pow 2).symm) with e | e
  · exact Or.inl (by rw [hs, e])
  · exact Or.inr (by rw [hs, e])

/-- **The classification.** -/
theorem classify {A : Row30.M5} (hA : A.det ≠ 0) {B : Row30.M3}
    (h : ∀ t : Row30.V3, Aᵀ * net t * A = net (B *ᵥ t)) :
    ∃ k : Fin 4, ∃ u : ℂ, u ≠ 0 ∧ A = u • M k := by
  have hb : Blk A := block_zero (commute_iota hA h)
  have h3 : Aᵀ * H₃ * A = net (B *ᵥ ![0, 0, 1]) := by simpa [net] using h ![0, 0, 1]
  obtain ⟨ε, hε, h43, h44⟩ := family hb hA h3
  have hs (t : Row30.V3) : B *ᵥ t = sFun ε (A 3 3) (A 3 4) t := s_eq hb hε h43 h44 (h t)
  have hK : A 3 3 ^ 2 - A 3 4 ^ 2 ≠ 0 := by
    intro hz
    apply hA
    rw [det_blk hb, h43, h44]
    rcases hε with rfl | rfl
    · linear_combination (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
        A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) * hz
    · linear_combination (-(A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
        A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))) * hz
  have hβ : A 3 4 = 0 := by
    refine beta_zero (δ := A.det ^ 2) hε hK fun t => ?_
    have e := congrArg Matrix.det (h t)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hs, det_net, det_net] at e
    linear_combination -e / 24
  set α := A 3 3 with hα
  have hα0 : α ≠ 0 := by
    intro h0
    apply hK
    rw [h0, hβ]
    ring
  have hs0 (t : Row30.V3) : B *ᵥ t = ![α ^ 2 * t 0, ε * α ^ 2 * t 1, α ^ 2 * t 2] := by
    rw [hs, hβ]
    funext i
    fin_cases i <;> simp [sFun]
  have hαα : α⁻¹ * α⁻¹ * α ^ 2 = 1 := by field_simp
  rcases hε with rfl | rfl
  · -- `α⁻¹A` is an isometry
    have hW (t : Row30.V3) : (α⁻¹ • A)ᵀ * net t * (α⁻¹ • A) = net t := by
      have e : net (B *ᵥ t) = α ^ 2 • net t := by
        rw [hs0]
        ext i j
        simp [net]
        ring
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h t, e,
        smul_smul, smul_smul, hαα, one_smul]
    have h33 : (α⁻¹ • A) 3 3 = 1 := by simp [← hα, hα0]
    rcases shape_of_iso (isometry_of_net hW) h33 with e | e
    · refine ⟨0, α, hα0, ?_⟩
      rw [show M 0 = shape 1 1 from rfl, ← e, smul_smul, mul_inv_cancel₀ hα0, one_smul]
    · refine ⟨1, α, hα0, ?_⟩
      rw [show M 1 = shape (-1) 1 from rfl, ← e, smul_smul, mul_inv_cancel₀ hα0, one_smul]
  · -- `α⁻¹AJ` is an isometry
    have hW (t : Row30.V3) : (α⁻¹ • (A * J))ᵀ * net t * (α⁻¹ • (A * J)) = net t := by
      have e : net (B *ᵥ t) = α ^ 2 • (Jᵀ * net t * J) := by
        rw [hs0, J_net]
        ext i j
        simp [net]
        ring
      have eJ : Jᵀ * (Jᵀ * net t * J) * J = net t := by
        rw [J_net, J_net]
        congr 1
        funext i
        fin_cases i <;> simp
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, show Jᵀ * Aᵀ * net t * (A * J) = Jᵀ * (Aᵀ * net t * A) * J by
          simp only [mul_assoc], h t, e, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
        hαα, one_smul, eJ]
    have h33 : (α⁻¹ • (A * J)) 3 3 = 1 := by
      simp [J, Matrix.mul_diagonal, ← hα, hα0]
    have hAJ : A = α • (α⁻¹ • (A * J)) * J := by
      simp only [smul_smul, mul_inv_cancel₀ hα0, one_smul, mul_assoc, J_mul_J, mul_one]
    rcases shape_of_iso (isometry_of_net hW) h33 with e | e
    · refine ⟨2, α, hα0, ?_⟩
      rw [hAJ, e, Matrix.smul_mul]; rfl
    · refine ⟨3, α, hα0, ?_⟩
      rw [hAJ, e, Matrix.smul_mul]; rfl

end

end Paper60.OpusBases.X57

#print axioms Paper60.OpusBases.X57.det_net
#print axioms Paper60.OpusBases.X57.node
#print axioms Paper60.OpusBases.X57.family
#print axioms Paper60.OpusBases.X57.beta_zero
#print axioms Paper60.OpusBases.X57.classify
