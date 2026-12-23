import Paper60.OpusBases.X98.Points
import Paper60.OpusBases.X98.Swap

/-! # A transport fixing `P₀` is a scalar

Let `A` transport the quadrics with `A P₀ ∝ P₀`. It fixes the vertex `e₀ = (P₀ − P₁)/(20√−2)`
(`X98.Lie.flag0`) and maps each `P_j` to a multiple of some `P_k` (`X98.Points.image_P`).

* Comparing coordinates, `A P₁ = λ P₁` and `A e₀ = λ e₀` with the same `λ`, and `A P₂` is a
  multiple of `P₂` or of `P₃`.
* If `A P₂ ∝ P₃` then `A P₂ = −λ P₃`; the first three columns of `(5/λ) A` are those of `5G` and
  `X98.Swap.no_swap` gives a contradiction.
* Otherwise `A P₂ = λ P₂`, so `A` is `λ` on `F₃ = ⟨e₀, P₀, P₂⟩` and the kernel lemma
  (`X98.Kern.kernel_id`) gives `A = λ · 1` (`stab_scalar`). -/

namespace Paper60.OpusBases.X98

open Matrix Finset

theorem Transports.smul {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) (c : ℂ) : Transports (c • A) ((c ^ 2) • T) := by
  intro l
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hT' l, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, Matrix.smul_apply, smul_eq_mul]
  ring_nf

theorem P01 : P 0 - P 1 = (20 * s2) • e0 := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
  fin_cases i <;> simp [P, εP, δP, Pi.single_apply] <;> ring

theorem P23 : P 2 - P 3 = (20 * s2) • e0 := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
  fin_cases i <;> simp [P, εP, δP, Pi.single_apply] <;> ring

/-- `2√5 e₁ = P₀ − P₂ + 20√5 e₀`. -/
theorem e1_eq : (2 * s5) • (Pi.single 1 1 : Fin 7 → ℂ) = P 0 - P 2 + (20 * s5) • e0 := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
  fin_cases i <;> simp [P, εP, δP, Pi.single_apply] <;> ring

/-- `2 e₂ = P₀ − p₀ e₀ − (5 + √5) e₁`. -/
theorem e2_eq : (2 : ℂ) • (Pi.single 2 1 : Fin 7 → ℂ) =
    P 0 - (-70 - 10 * s5 + 10 * s2) • e0 - (5 + s5) • (Pi.single 1 1 : Fin 7 → ℂ) := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
  fin_cases i <;> simp [P, εP, δP, Pi.single_apply] <;> ring

theorem inj_of_det {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0) {v : Fin 7 → ℂ}
    (h : A *ᵥ v = 0) : v = 0 := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have := congrArg (fun w => A⁻¹ *ᵥ w) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ hAu] using this

/-- **Matching coordinates.** `c P_k = c' P_m + γ e₀` with `c ≠ 0` forces `ε_k = ε_m`, `c' = c`
and `γ = c (p_k − p_m)`. -/
theorem match_pts {c c' γ : ℂ} {k m : Fin 4} (hc : c ≠ 0) (h : c • P k = c' • P m + γ • e0) :
    εP k = εP m ∧ c' = c ∧ γ = c * (P k 0 - P m 0) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [e0] at h0 h1 h2
  simp only [P] at h1 h2
  simp at h1 h2
  have hcc : c' = c := h2.symm
  rw [hcc] at h1 h0
  refine ⟨?_, hcc, by linear_combination -h0⟩
  have : c * s5 * (εP k - εP m) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp this with h | h
  · exact absurd ((mul_eq_zero.mp h).resolve_left hc) s5_ne
  · exact sub_eq_zero.mp h

theorem p_diff01 : P 0 0 - P 1 0 = 20 * s2 := by simp [P, εP, δP]; ring
theorem p_diff23 : P 2 0 - P 3 0 = 20 * s2 := by simp [P, εP, δP]; ring

/-- Columns of a matrix through `mulVec`. -/
theorem col_single (A : Matrix (Fin 7) (Fin 7) ℂ) (i : Fin 7) (a : Fin 7) :
    (A *ᵥ Pi.single i 1) a = A a i := col_eq A a i

theorem eps_pos (k : Fin 4) (h : εP k = εP 0) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all [εP] <;> norm_num at h

theorem eps_neg (k : Fin 4) (h : εP k = εP 2) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all [εP] <;> norm_num at h

/-- The columns of `5G`. -/
noncomputable def uC (i : Fin 3) : Fin 7 → ℂ := fun a => ev5 (uZ i a)

theorem v1_eq : (2 * s5) • ((1 / 5 : ℂ) • uC 1) = P 0 + P 3 + (20 * s5) • e0 := by
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, uC]
  fin_cases a
  · simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]; linear_combination (-28 : ℂ) * s5_sq
  · simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]; linear_combination (2 : ℂ) * s5_sq
  · simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]; linear_combination (4 / 5 : ℂ) * s5_sq
  all_goals simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]

theorem v1_eq' : (2 * s5) • ((1 / 5 : ℂ) • uC 1) = P 0 + P 3 + (20 * s5) • e0 := v1_eq

theorem v2_eq : (2 : ℂ) • ((1 / 5 : ℂ) • uC 2) =
    P 0 - (-70 - 10 * s5 + 10 * s2) • e0 - (5 + s5) • ((1 / 5 : ℂ) • uC 1) := by
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0, uC]
  fin_cases a
  · simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]; linear_combination (-14 : ℂ) * s5_sq
  · simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]; linear_combination s5_sq
  · simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]; linear_combination (2 / 5 : ℂ) * s5_sq
  all_goals simp [P, εP, δP, uZ, ev5_apply, Pi.single_apply]

theorem uC0 : (1 / 5 : ℂ) • uC 0 = e0 := by
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, e0, uC]
  fin_cases a <;> simp [uZ, ev5_apply, Pi.single_apply, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat]

/-- **The stabilizer of `P₀` consists of scalars.** -/
theorem stab_scalar {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) {c₀ : ℂ}
    (h0 : A *ᵥ P 0 = c₀ • P 0) : ∃ μ : ℂ, A = μ • 1 := by
  -- the vertex
  set lam := A 0 0 with hlam
  have he0 : A *ᵥ e0 = lam • e0 := by
    funext i
    rw [show (A *ᵥ e0) i = A i 0 from col_eq A i 0]
    by_cases hi : i = 0
    · subst hi; simp [e0, hlam]
    · rw [flag0 hA hT i hi]; simp [e0, Pi.single_apply, hi]
  have hc0 : c₀ ≠ 0 := by
    intro h
    rw [h, zero_smul] at h0
    exact P_ne 0 (inj_of_det hA h0)
  have hs2 : (20 : ℂ) * s2 ≠ 0 := mul_ne_zero (by norm_num) s2_ne
  -- step 1: `A P₁ = c₀ P₁` and `λ = c₀`
  obtain ⟨k1, c1, hc1, h1⟩ := image_P hA hT 1
  have hP1 : P 1 = P 0 - (20 * s2) • e0 := by rw [← P01]; abel
  have hA1 : c1 • P k1 = c₀ • P 0 + (-(20 * s2 * lam)) • e0 := by
    rw [← h1, hP1, mulVec_sub, mulVec_smul, h0, he0, smul_smul, neg_smul, sub_eq_add_neg]
  obtain ⟨hε1, hcc1, hγ1⟩ := match_pts hc1 hA1
  subst hcc1
  have hlam1 : lam = c₀ ∧ k1 = 1 := by
    rcases eps_pos k1 hε1 with rfl | rfl
    · exfalso
      have hz' : s2 = 0 ∨ lam = 0 := by simpa using hγ1
      rcases hz' with h | h
      · exact s2_ne h
      · have hz : A *ᵥ e0 = 0 := by rw [he0, h, zero_smul]
        exact absurd (congrFun (inj_of_det hA hz) 0) (by simp [e0])
    · refine ⟨?_, rfl⟩
      have hd := p_diff01
      have : (20 * s2) * (lam - c₀) = 0 := by linear_combination -hγ1 + c₀ * hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs2)
  obtain ⟨hlamc, hk1⟩ := hlam1
  subst hk1
  -- step 2: `A P₂ ∝ P₂` or `P₃`
  obtain ⟨k2, c2, hc2, h2⟩ := image_P hA hT 2
  have hk2 : k2 = 2 ∨ k2 = 3 := by
    have hfix (m : Fin 4) (hm : m = 0 ∨ m = 1) : A *ᵥ P m = c₀ • P m := by
      rcases hm with rfl | rfl
      · exact h0
      · exact h1
    by_contra hne
    have hm : k2 = 0 ∨ k2 = 1 := by fin_cases k2 <;> simp_all
    have hz : A *ᵥ (P 2 - (c2 / c₀) • P k2) = 0 := by
      rw [mulVec_sub, mulVec_smul, h2, hfix k2 hm, smul_smul, div_mul_cancel₀ _ hc0, sub_self]
    have hP := inj_of_det hA hz
    have e2 := congrFun hP 2
    have e1 := congrFun hP 1
    simp [P, εP] at e1 e2
    have hcc : c2 / c₀ = 1 := by linear_combination -e2 / 2
    rw [hcc] at e1
    rcases hm with rfl | rfl <;> simp at e1 <;>
      exact s5_ne (by linear_combination -e1 / 2)
  -- step 3: `A P₃`
  obtain ⟨k3, c3, hc3, h3⟩ := image_P hA hT 3
  have hP3 : P 3 = P 2 - (20 * s2) • e0 := by rw [← P23]; abel
  have hA3 : c3 • P k3 = c2 • P k2 + (-(20 * s2 * c₀)) • e0 := by
    rw [← h3, hP3, mulVec_sub, mulVec_smul, h2, he0, hlamc, smul_smul, neg_smul,
      sub_eq_add_neg]
  obtain ⟨hε3, hcc3, hγ3⟩ := match_pts hc3 hA3
  subst hcc3
  rcases hk2 with rfl | rfl
  · -- `A P₂ = c₀ P₂`: `A` is `c₀` on `F₃`
    have hc2' : c2 = c₀ := by
      rcases eps_neg k3 hε3 with rfl | rfl
      · exfalso
        have hz' : s2 = 0 ∨ c₀ = 0 := by simpa using hγ3
        rcases hz' with h | h
        · exact s2_ne h
        · exact hc0 h
      · have hd := p_diff23
        have : (20 * s2) * (c2 - c₀) = 0 := by linear_combination hγ3 - c2 * hd
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs2)
    rw [hc2'] at h2
    have hcol0 : A *ᵥ Pi.single 0 1 = c₀ • Pi.single 0 1 := by
      rw [show (Pi.single 0 1 : Fin 7 → ℂ) = e0 from rfl, he0, hlamc]
    have hcol1 : A *ᵥ Pi.single 1 1 = c₀ • Pi.single 1 1 := by
      have hs5 : (2 * s5) ≠ 0 := mul_ne_zero (by norm_num) s5_ne
      have e := congrArg (fun v => A *ᵥ v) e1_eq
      simp only [mulVec_smul, mulVec_add, mulVec_sub, h0, h2, he0, hlamc] at e
      have e' : (2 * s5) • (A *ᵥ Pi.single 1 1) = (2 * s5) • (c₀ • Pi.single 1 1) := by
        rw [e, smul_comm (2 * s5) c₀, e1_eq, smul_add, smul_sub, smul_smul, smul_smul, mul_comm c₀]
      exact smul_right_injective _ hs5 e'
    have hcol2 : A *ᵥ Pi.single 2 1 = c₀ • Pi.single 2 1 := by
      have e := congrArg (fun v => A *ᵥ v) e2_eq
      simp only [mulVec_smul, mulVec_sub, h0, he0, hlamc, hcol1] at e
      have e' : (2 : ℂ) • (A *ᵥ Pi.single 2 1) = (2 : ℂ) • (c₀ • Pi.single 2 1) := by
        rw [e, smul_comm (2 : ℂ) c₀, e2_eq, smul_sub, smul_sub, smul_comm c₀ _ e0,
          smul_comm c₀ (5 + s5)]
      exact smul_right_injective _ (by norm_num) e'
    -- the kernel lemma for `c₀⁻¹ A`
    have hT' := hT.smul c₀⁻¹
    have hcol (i : Fin 7) (hi : i.val ≤ 2) (a : Fin 7) :
        (c₀⁻¹ • A) a i = if a = i then 1 else 0 := by
      have hc : A *ᵥ Pi.single i 1 = c₀ • Pi.single i 1 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact hcol0
        · exact hcol1
        · exact hcol2
      have := congrFun hc a
      rw [col_single] at this
      rw [Matrix.smul_apply, this, smul_eq_mul, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    have hI := kernel_id hT' hcol
    refine ⟨c₀, ?_⟩
    rw [← hI, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · -- `A P₂ = −c₀ P₃`: excluded
    exfalso
    have hc2' : c2 = -c₀ := by
      rcases eps_neg k3 hε3 with rfl | rfl
      · have hd := p_diff23
        have : (20 * s2) * (c2 + c₀) = 0 := by linear_combination -hγ3 - c2 * hd
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hs2)
      · exfalso
        have hz' : s2 = 0 ∨ c₀ = 0 := by simpa using hγ3
        rcases hz' with h | h
        · exact s2_ne h
        · exact hc0 h
    rw [hc2', neg_smul] at h2
    -- the first three columns of `A` are `c₀/5` times those of `5G`
    have hcol0 : A *ᵥ Pi.single 0 1 = c₀ • ((1 / 5 : ℂ) • uC 0) := by
      rw [uC0, show (Pi.single 0 1 : Fin 7 → ℂ) = e0 from rfl, he0, hlamc]
    have hcol1 : A *ᵥ Pi.single 1 1 = c₀ • ((1 / 5 : ℂ) • uC 1) := by
      have hs5 : (2 * s5) ≠ 0 := mul_ne_zero (by norm_num) s5_ne
      have e := congrArg (fun v => A *ᵥ v) e1_eq
      simp only [mulVec_smul, mulVec_add, mulVec_sub, h0, h2, he0, hlamc] at e
      have e' : (2 * s5) • (A *ᵥ Pi.single 1 1) = (2 * s5) • (c₀ • ((1 / 5 : ℂ) • uC 1)) := by
        rw [e, smul_comm (2 * s5) c₀, v1_eq]
        module
      exact smul_right_injective _ hs5 e'
    have hcol2 : A *ᵥ Pi.single 2 1 = c₀ • ((1 / 5 : ℂ) • uC 2) := by
      have e := congrArg (fun v => A *ᵥ v) e2_eq
      simp only [mulVec_smul, mulVec_sub, h0, he0, hlamc, hcol1] at e
      have e' : (2 : ℂ) • (A *ᵥ Pi.single 2 1) = (2 : ℂ) • (c₀ • ((1 / 5 : ℂ) • uC 2)) := by
        rw [e, smul_comm (2 : ℂ) c₀, v2_eq]
        module
      exact smul_right_injective _ (by norm_num) e'
    have hT' := hT.smul (5 * c₀⁻¹)
    apply no_swap hT'
    intro i a
    have hc : A *ᵥ Pi.single (c3 i) 1 = c₀ • ((1 / 5 : ℂ) • uC i) := by
      fin_cases i
      · exact hcol0
      · exact hcol1
      · exact hcol2
    have := congrFun hc a
    rw [col_single] at this
    rw [Matrix.smul_apply, this, smul_eq_mul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, uC]
    field_simp

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.stab_scalar
