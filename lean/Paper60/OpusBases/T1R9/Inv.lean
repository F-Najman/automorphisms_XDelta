import Paper60.OpusBases.T1R9.Lines

/-! # The invariant of the lines: edges and diagonals of a pentagon

On the line `ℓ_ij` the three points `s_ijm` (`m ∉ {i, j}`) are normalized to `n_ijm = c_ijm s_ijm`
with `Σ_m n_ijm = 0` (`nC_sum`); two of them are independent (`nC_indep`). With the values
`v_ijm = q_C(n_ijm)` (twice the residual quadric), `E₁ = Σ_m v_ijm` and `P₂ = Σ_m v_ijm²`,

  `den(i, j) · P₂ = 19 E₁²`, `E₁ ≠ 0`, `den = 49` on the edges `{k, k + 1}` and `25` otherwise

(`T1R9.inv_values`). For a transport `A` with congruence `P` and permutation `π`, `A` maps the
normalized points of `ℓ_{π i π j}` to a common multiple `ρ` of those of `ℓ_ij` (`A_n`), and
`q_C(A x) = T₀₀ q_C(x)` on the surface (`qf0_S`). So `P₂/E₁²` is invariant and `π` preserves the
edges of the pentagon (`den_perm`, `adj_perm`). -/

namespace Paper60.OpusBases.T1R9

open Matrix Finset

noncomputable def nC (i j m : Fin 5) : Fin 6 → ℂ := fun t => ev (nK i j m t)

theorem nC_eq (i j m : Fin 5) : nC i j m = ev (cK i j m) • sC i j m := by
  funext t
  simp [nC, nK, ev_mul, sC]

theorem nC_sum (i j : Fin 5) (hij : i ≠ j) : ∑ m, nC i j m = 0 := by
  funext t
  have := congrArg (fun v => ev (v t)) (nK_sum i j hij)
  simp only [Finset.sum_apply, ev_sum, Pi.zero_apply, ev_zero] at this
  simpa [nC] using this

theorem nC_diag (i j : Fin 5) : nC i j i = 0 ∧ nC i j j = 0 := by
  constructor <;> (funext t; simp [nC, nK, (cK_diag i j).1, (cK_diag i j).2, kmul, ev_def])

theorem cC_ne (i j m : Fin 5) (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) : ev (cK i j m) ≠ 0 := by
  obtain ⟨b, n, h, hn⟩ := cK_inv i j hij m hi hj
  exact ev_ne_zero b hn h

theorem sum_split {M : Type*} [AddCommMonoid M] (i j : Fin 5) (hij : i ≠ j) (F : Fin 5 → M) :
    ∑ m, F m = F i + F j + F (comp3 i j).1 + F (comp3 i j).2.1 + F (comp3 i j).2.2 := by
  rw [Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [comp3] at hij ⊢ <;> abel

/-- **Two of the three points of a line are independent.** -/
theorem nC_indep (i j : Fin 5) (hij : i ≠ j) (d : Fin 5 → ℂ) (h : ∑ m, d m • nC i j m = 0)
    (m : Fin 5) (hi : m ≠ i) (hj : m ≠ j) : d m = d (comp3 i j).2.2 := by
  set m1 := (comp3 i j).1
  set m2 := (comp3 i j).2.1
  set m3 := (comp3 i j).2.2
  obtain ⟨n1, n2⟩ := nC_diag i j
  have hs := nC_sum i j hij
  rw [sum_split i j hij] at h hs
  rw [n1, n2, smul_zero, smul_zero, zero_add, zero_add] at h
  rw [n1, n2, zero_add, zero_add] at hs
  -- `(d₁ − d₃) n₁ + (d₂ − d₃) n₂ = 0`
  have h' : (d m1 - d m3) • nC i j m1 + (d m2 - d m3) • nC i j m2 = 0 := by
    have e3 : nC i j m3 = -(nC i j m1 + nC i j m2) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
    rw [e3] at h
    rw [sub_smul, sub_smul]
    rw [← sub_eq_zero.mpr h]
    simp only [smul_neg, smul_add]
    abel
  set e := (cord i j).1
  set f := (cord i j).2
  have he := congrFun h' e
  have hf := congrFun h' f
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he hf
  have hmin := ev_ne_zero _ (minor_inv i j hij).2 (minor_inv i j hij).1
  rw [ev_sub, ev_mul, ev_mul] at hmin
  have hm : nC i j m1 e * nC i j m2 f - nC i j m1 f * nC i j m2 e ≠ 0 := hmin
  have d1 : d m1 - d m3 = 0 := by
    have : (d m1 - d m3) * (nC i j m1 e * nC i j m2 f - nC i j m1 f * nC i j m2 e) = 0 := by
      linear_combination nC i j m2 f * he - nC i j m2 e * hf
    exact (mul_eq_zero.mp this).resolve_right hm
  have d2 : d m2 - d m3 = 0 := by
    have : (d m2 - d m3) * (nC i j m1 e * nC i j m2 f - nC i j m1 f * nC i j m2 e) = 0 := by
      linear_combination nC i j m1 e * hf - nC i j m1 f * he
    exact (mul_eq_zero.mp this).resolve_right hm
  rcases (comp3_spec i j hij m).mp ⟨hi, hj⟩ with h1 | h1 | h1
  · rw [h1]; linear_combination d1
  · rw [h1]; linear_combination d2
  · rw [h1]

/-- **`A` maps the normalized points of `ℓ_{π i π j}` to a common multiple of those of `ℓ_ij`.** -/
theorem A_n {A : Matrix (Fin 6) (Fin 6) ℂ} (C : Cong A) {π : Equiv.Perm (Fin 5)}
    {μ : Fin 5 → ℂ} (hf : ∀ i, C.Pᵀ * ωC i * C.P = μ i • ωC (π i)) (i j : Fin 5) (hij : i ≠ j) :
    ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ m, A *ᵥ nC (π i) (π j) (π m) = ρ • nC i j m := by
  have hπ : π i ≠ π j := fun e => hij (π.injective e)
  have hk : ∀ m, ∃ κ : ℂ, (m ≠ i ∧ m ≠ j) →
      (κ ≠ 0 ∧ A *ᵥ sC (π i) (π j) (π m) = κ • sC i j m) := by
    intro m
    by_cases hm : m ≠ i ∧ m ≠ j
    · obtain ⟨κ, hκ, e⟩ := A_s C hf i j m hij (Ne.symm hm.1) (Ne.symm hm.2)
      exact ⟨κ, fun _ => ⟨hκ, e⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose κ hκ using hk
  set d : Fin 5 → ℂ := fun m => ev (cK (π i) (π j) (π m)) * κ m / ev (cK i j m)
  have hd : ∀ m, A *ᵥ nC (π i) (π j) (π m) = d m • nC i j m := by
    intro m
    by_cases hm : m ≠ i ∧ m ≠ j
    · have hc := cC_ne i j m hij hm.1 hm.2
      rw [nC_eq, nC_eq, mulVec_smul, (hκ m hm).2, smul_smul, smul_smul]
      congr 1
      simp only [d]
      field_simp
    · have : m = i ∨ m = j := by tauto
      rcases this with rfl | rfl
      · rw [(nC_diag (π m) (π j)).1, (nC_diag m j).1, mulVec_zero, smul_zero]
      · rw [(nC_diag (π i) (π m)).2, (nC_diag i m).2, mulVec_zero, smul_zero]
  have hsum : ∑ m, d m • nC i j m = 0 := by
    simp only [← hd, ← mulVec_sum]
    rw [Equiv.sum_comp π (fun m => nC (π i) (π j) m), nC_sum _ _ hπ, mulVec_zero]
  set m3 := (comp3 i j).2.2
  have hm3 : m3 ≠ i ∧ m3 ≠ j := ((comp3_spec i j hij m3).mpr (Or.inr (Or.inr rfl)))
  refine ⟨d m3, ?_, fun m => ?_⟩
  · have hc := cC_ne i j m3 hij hm3.1 hm3.2
    have hc' := cC_ne (π i) (π j) (π m3) hπ (fun e => hm3.1 (π.injective e))
      (fun e => hm3.2 (π.injective e))
    exact div_ne_zero (mul_ne_zero hc' (hκ m3 hm3).1) hc
  · by_cases hm : m ≠ i ∧ m ≠ j
    · rw [hd m, nC_indep i j hij d hsum m hm.1 hm.2]
    · have : m = i ∨ m = j := by tauto
      rcases this with rfl | rfl
      · rw [(nC_diag (π m) (π j)).1, (nC_diag m j).1, mulVec_zero, smul_zero]
      · rw [(nC_diag (π i) (π m)).2, (nC_diag i m).2, mulVec_zero, smul_zero]

/-! ### The residual quadric on the surface -/

theorem qf_smul (k : Fin 6) (c : ℂ) (x : Fin 6 → ℂ) : qf k (c • x) = c ^ 2 * qf k x := by
  simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- On points `x` with decomposable `Ω(x)` (points of the surface), a transport multiplies the
residual quadric by `T₀₀`. -/
theorem qf0_S {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T)
    (x : Fin 6 → ℂ) (u v : Fin 5 → ℂ) (hx : Om x = wedgeC u v) :
    qf 0 (A *ᵥ x) = T 0 0 * qf 0 x := by
  rw [qf_transport hT, Fin.sum_univ_succ]
  have : ∀ j : Fin 5, qf j.succ x = 0 := fun j => by rw [qf_pf, hx, Pf_wedge, mul_zero]
  simp [this]

theorem nC_S (i j m : Fin 5) (hij : i ≠ j) : ∃ u v : Fin 5 → ℂ, Om (nC i j m) = wedgeC u v := by
  by_cases hm : m ≠ i ∧ m ≠ j
  · obtain ⟨k, l, h3, h4, h6, h7, h8, h9, h10⟩ := exists_compl i j m hij (Ne.symm hm.1)
      (Ne.symm hm.2)
    refine ⟨ev (cK i j m) • yC i j, yC k l, ?_⟩
    rw [nC_eq, Om_smul, Om_sC i j m k l hij (Ne.symm hm.1) h3 h4 (Ne.symm hm.2) h6 h7 h8 h9 h10]
    ext a b
    simp [wedgeC]
    ring
  · have : m = i ∨ m = j := by tauto
    refine ⟨0, 0, ?_⟩
    rcases this with rfl | rfl
    · rw [(nC_diag m j).1]; ext a b; simp [Om, wedgeC]
    · rw [(nC_diag i m).2]; ext a b; simp [Om, wedgeC]

/-! ### The values -/

noncomputable def vC (i j m : Fin 5) : ℂ := qf 0 (nC i j m)

theorem vC_ev (i j m : Fin 5) : vC i j m = ev (vK i j m) := by
  simp only [vC, qf, vK, kquad, ev_sum, ev_zsmul, ev_mul, dotProduct, mulVec, QC_apply, nC,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def E1C (i j : Fin 5) : ℂ := ∑ m, vC i j m

noncomputable def P2C (i j : Fin 5) : ℂ := ∑ m, vC i j m ^ 2

theorem inv_C (i j : Fin 5) (hij : i ≠ j) : (den i j : ℂ) * P2C i j = 19 * E1C i j ^ 2 := by
  have := congrArg ev (inv_values i j hij)
  rw [ev_zsmul, ev_zsmul, ev_mul] at this
  simp only [P2K, E1K, ev_sum, ev_mul] at this
  simp only [P2C, E1C, vC_ev, sq]
  push_cast at this
  exact this

theorem E1C_ne (i j : Fin 5) (hij : i ≠ j) : E1C i j ≠ 0 := by
  have h := ev_ne_zero _ (e1_inv i j hij).2 (e1_inv i j hij).1
  simp only [E1K, ev_sum] at h
  simpa [E1C, vC_ev] using h

theorem den_ne (i j : Fin 5) : (den i j : ℂ) ≠ 0 := by
  unfold den; split_ifs <;> norm_num

/-- **The permutation preserves the invariant.** -/
theorem den_perm {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T)
    (C : Cong A) {π : Equiv.Perm (Fin 5)} {μ : Fin 5 → ℂ}
    (hf : ∀ i, C.Pᵀ * ωC i * C.P = μ i • ωC (π i)) (i j : Fin 5) (hij : i ≠ j) :
    den (π i) (π j) = den i j := by
  have hπ : π i ≠ π j := fun e => hij (π.injective e)
  obtain ⟨ρ, hρ, hn⟩ := A_n C hf i j hij
  have hτ := T00_ne hA hT
  have hv : ∀ m, T 0 0 * vC (π i) (π j) (π m) = ρ ^ 2 * vC i j m := by
    intro m
    obtain ⟨u, v, huv⟩ := nC_S (π i) (π j) (π m) hπ
    rw [vC, vC, ← qf0_S hA hT _ u v huv, hn m, qf_smul]
  have hE : T 0 0 * E1C (π i) (π j) = ρ ^ 2 * E1C i j := by
    simp only [E1C, Finset.mul_sum]
    rw [← Equiv.sum_comp π (fun m => T 0 0 * vC (π i) (π j) m)]
    exact Finset.sum_congr rfl fun m _ => hv m
  have hP : T 0 0 ^ 2 * P2C (π i) (π j) = ρ ^ 4 * P2C i j := by
    simp only [P2C, Finset.mul_sum]
    rw [← Equiv.sum_comp π (fun m => T 0 0 ^ 2 * vC (π i) (π j) m ^ 2)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := hv m
    linear_combination (T 0 0 * vC (π i) (π j) (π m) + ρ ^ 2 * vC i j m) * this
  have h1 := inv_C (π i) (π j) hπ
  have h2 := inv_C i j hij
  have hE1 := E1C_ne i j hij
  have hP2 : P2C i j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact hE1 (by simpa using h2.symm)
  -- `den(π) ρ⁴ P₂ = den ρ⁴ P₂`
  have key : ((den (π i) (π j) : ℂ) - den i j) * (ρ ^ 4 * P2C i j) = 0 := by
    linear_combination -(den (π i) (π j) : ℂ) * hP + T 0 0 ^ 2 * h1 + 19 * (T 0 0 * E1C (π i) (π j) +
      ρ ^ 2 * E1C i j) * hE - ρ ^ 4 * h2
  have := (mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero 4 hρ) hP2)
  exact_mod_cast sub_eq_zero.mp this

theorem adj_iff_den (i j : Fin 5) (hij : i ≠ j) : adj i j ↔ den i j = 49 := by
  revert i j; decide

/-- **The permutation preserves the edges of the pentagon.** -/
theorem adj_perm {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T)
    (C : Cong A) {π : Equiv.Perm (Fin 5)} {μ : Fin 5 → ℂ}
    (hf : ∀ i, C.Pᵀ * ωC i * C.P = μ i • ωC (π i)) (i j : Fin 5) (hij : i ≠ j) :
    adj (π i) (π j) ↔ adj i j := by
  have hπ : π i ≠ π j := fun e => hij (π.injective e)
  rw [adj_iff_den _ _ hπ, adj_iff_den _ _ hij, den_perm hA hT C hf i j hij]

end Paper60.OpusBases.T1R9
