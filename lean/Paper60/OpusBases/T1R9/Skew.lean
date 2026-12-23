import Paper60.OpusBases.T1R9.Syz

/-! # Transports act on `Ω` by congruence

The skew-symmetric structure of the syzygies is unique: a matrix `H` with `H AZ_i = AZ_i Hᵀ` for
all `i` is a scalar (`commutant`, a linear certificate). For a transport `A` of the quadrics,
`2 Ω(A x) T_S = G Ω(x)` (`T1R9.Om_transport`), and skew-symmetry of `Ω(A x)` gives
`H Ω(x) = Ω(x) Hᵀ` for `H = T_Sᵀ G`. Hence `H` is a scalar and

  `Ω(A x) = c · P Ω(x) Pᵀ`, `P = T_S⁻ᵀ`, `c ≠ 0` (`congruence`).

Moreover `T 0 0 ≠ 0`: the residual quadric is transported to a nonzero multiple of itself modulo
the quadrics of the del Pezzo surface (`T00_ne`). -/

namespace Paper60.OpusBases.T1R9

open Matrix Finset
open Paper60.OpusBases.X98 (sdot lin_cert')

/-- The coefficient of `H_v` in `(H AZ_i − AZ_i Hᵀ)_{ab}`, `e = (i, a, b)`. -/
def ccM (e : Fin 6 × Fin 5 × Fin 5) (v : Fin 5 × Fin 5) : ℤ :=
  (if v.1 = e.2.1 then AZ e.1 v.2 e.2.2 else 0) - (if v.1 = e.2.2 then AZ e.1 e.2.1 v.2 else 0)

/-- The target `H_{ab} − δ_{ab} H₀₀`. -/
def ccT (a b : Fin 5) (v : Fin 5 × Fin 5) : ℤ :=
  (if v = (a, b) then 1 else 0) - (if a = b ∧ v = (0, 0) then 1 else 0)

def cflat (a b : Fin 5) : Fin 25 := ⟨5 * a + b, by omega⟩

theorem cc_cert : ∀ (a b : Fin 5) (v : Fin 5 × Fin 5),
    sdot (lamC (cflat a b)).2 (fun e => ccM e v) = (lamC (cflat a b)).1 * ccT a b v := by
  decide +kernel

theorem cc_ne : ∀ a b, (lamC (cflat a b)).1 ≠ 0 := by decide +kernel

/-- **The commutant certificate.** -/
theorem commutant (H : Matrix (Fin 5) (Fin 5) ℂ) (h : ∀ i, H * AC i = AC i * Hᵀ) :
    H = H 0 0 • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  ext a b
  have hu : ∀ e : Fin 6 × Fin 5 × Fin 5, ∑ v : Fin 5 × Fin 5, (ccM e v : ℂ) * H v.1 v.2 = 0 := by
    rintro ⟨i, c, d⟩
    have := congrFun (congrFun (h i) c) d
    simp only [Matrix.mul_apply, transpose_apply, AC, Matrix.map_apply] at this
    rw [Fintype.sum_prod_type]
    simp only [ccM, Int.cast_sub, Int.cast_ite, Int.cast_zero, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun x y => if x = d then (AZ i c y : ℂ) * H x y else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun x y => if x = c then (AZ i y d : ℂ) * H x y else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e1 : ∑ y, (AZ i y d : ℂ) * H c y = ∑ y, H c y * (AZ i y d : ℂ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e2 : ∑ y, (AZ i c y : ℂ) * H d y = ∑ y, (AZ i c y : ℂ) * H d y := rfl
    rw [e1, this, sub_self]
  have hc := lin_cert' ccM (lamC (cflat a b)).2 (fun v => (lamC (cflat a b)).1 * ccT a b v)
    (cc_cert a b) (fun v => H v.1 v.2) hu
  simp only [Int.cast_mul, ccT, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] at hc
  have hD : ((lamC (cflat a b)).1 : ℂ) ≠ 0 := by exact_mod_cast cc_ne a b
  have hs : ∑ v : Fin 5 × Fin 5, ((if v = (a, b) then (1 : ℂ) else 0) -
      (if a = b ∧ v = (0, 0) then 1 else 0)) * H v.1 v.2 = 0 := by
    have : ∑ v : Fin 5 × Fin 5, ((lamC (cflat a b)).1 : ℂ) * ((if v = (a, b) then (1 : ℂ) else 0) -
        (if a = b ∧ v = (0, 0) then 1 else 0)) * H v.1 v.2 = 0 := hc
    simp only [mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left hD
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul] at hs
  rw [Finset.sum_ite_eq'] at hs
  simp only [Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hs ⊢
  by_cases hab : a = b
  · subst hab
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
    simp only [ite_true, mul_one]
    linear_combination hs
  · simp only [hab, false_and, ite_false, Finset.sum_const_zero, sub_zero] at hs
    simp only [hab, ite_false, mul_zero]
    exact hs

/-! ### The residual coefficient and the block `T_S` -/

theorem det_T {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T) :
    T.det = T 0 0 * (TS T).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [T_S0 hA hT, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul]
  congr 1

theorem T00_ne {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T) :
    T 0 0 ≠ 0 := by
  have h := T_det_ne hA hT
  rw [det_T hA hT] at h
  exact left_ne_zero_of_mul h

theorem TS_det_ne {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T) :
    (TS T).det ≠ 0 := by
  have h := T_det_ne hA hT
  rw [det_T hA hT] at h
  exact right_ne_zero_of_mul h

theorem Om_transpose (x : Fin 6 → ℂ) : (Om x)ᵀ = -Om x := by
  ext a b
  simp [Om_skew x a b]

/-- **Congruence.** -/
theorem congruence {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T) :
    ∃ (c : ℂ) (P : Matrix (Fin 5) (Fin 5) ℂ), c ≠ 0 ∧ P.det ≠ 0 ∧
      ∀ x, Om (A *ᵥ x) = c • (P * Om x * Pᵀ) := by
  set S := TS T
  set G := GS A T
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr (TS_det_ne hA hT)
  have hO : ∀ x, (2 : ℂ) • (Om (A *ᵥ x) * S) = G * Om x := Om_transport hT
  set H := Sᵀ * G
  have hH : ∀ x, H * Om x = Om x * Hᵀ := by
    intro x
    have h1 := congrArg Matrix.transpose (hO x)
    rw [transpose_smul, transpose_mul, transpose_mul, Om_transpose, Om_transpose] at h1
    -- `2 Sᵀ (−Y) = (−X) Gᵀ`
    have h2 : (2 : ℂ) • (Sᵀ * Om (A *ᵥ x)) = Om x * Gᵀ := by
      have : (2 : ℂ) • (Sᵀ * -Om (A *ᵥ x)) = -Om x * Gᵀ := h1
      rw [Matrix.mul_neg, Matrix.neg_mul, smul_neg] at this
      exact neg_inj.mp this
    calc H * Om x = Sᵀ * (G * Om x) := by rw [Matrix.mul_assoc]
      _ = Sᵀ * ((2 : ℂ) • (Om (A *ᵥ x) * S)) := by rw [hO x]
      _ = ((2 : ℂ) • (Sᵀ * Om (A *ᵥ x))) * S := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = Om x * Gᵀ * S := by rw [h2]
      _ = Om x * Hᵀ := by rw [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hcomm := commutant H fun i => by
    have := hH (Pi.single i 1)
    rwa [Om_single] at this
  set h := H 0 0
  -- `G = h S⁻ᵀ`
  have hSt : IsUnit (Sᵀ).det := by rw [det_transpose]; exact hS
  have hG : G = h • (Sᵀ)⁻¹ := by
    have : Sᵀ * G = h • (1 : Matrix (Fin 5) (Fin 5) ℂ) := hcomm
    calc G = (Sᵀ)⁻¹ * (Sᵀ * G) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSt, Matrix.one_mul]
      _ = h • (Sᵀ)⁻¹ := by rw [this, Matrix.mul_smul, Matrix.mul_one]
  have hY : ∀ x, Om (A *ᵥ x) = (h / 2) • ((S⁻¹)ᵀ * Om x * (S⁻¹)ᵀᵀ) := by
    intro x
    have e := hO x
    rw [hG, Matrix.smul_mul] at e
    have e2 : Om (A *ᵥ x) = ((2 : ℂ)⁻¹ • ((2 : ℂ) • (Om (A *ᵥ x) * S))) * S⁻¹ := by
      rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul, Matrix.mul_assoc,
        mul_nonsing_inv _ hS, Matrix.mul_one]
    rw [e2, e, transpose_transpose, transpose_nonsing_inv, smul_smul, Matrix.smul_mul,
      div_eq_inv_mul]
  refine ⟨h / 2, (S⁻¹)ᵀ, ?_, ?_, ?_⟩
  · intro h0
    apply hA
    have hz : ∀ x, A *ᵥ x = 0 := fun x => Om_inj (by rw [hY x, h0, zero_smul])
    have : A = 0 := by
      ext i j
      have := congrFun (hz (Pi.single j 1)) i
      simpa [mulVec_single] using this
    rw [this, det_zero]
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det S hS).ne_zero
  · exact hY

end Paper60.OpusBases.T1R9
