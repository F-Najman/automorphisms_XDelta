import Paper60.OpusBases.X98.Quad
import Paper60.OpusBases.X98.KernData
import Paper60.OpusBases.X98.Lin

/-! # The kernel lemma: a transport fixing `e₀, e₁, e₂` is the identity

If a transport `A` fixes `e₀, …, e_kn`, then for `i ≤ kn` the entries `(i, j)` of
`Aᵀ QC_l A = Σₖ T_lk QC_k` are linear in the remaining entries of `A` and in `T`:
`Σ_b QZ_l[i, b] A[b, j] = Σₖ T[l, k] QZ_k[i, j]` (`row_eq`). Two rounds of linear elimination
(`X98.KernData`) show that a transport fixing `e₀, e₁, e₂` fixes `e₃, e₄` (stage one), hence
`e₅, e₆` (stage two): it is the identity (`kernel_id`). -/

namespace Paper60.OpusBases.X98

open Matrix Finset

/-- The unknowns: the entries of `A`, those of `T`, and the constant `1`. -/
abbrev KU := (Fin 7 × Fin 7) ⊕ ((Fin 10 × Fin 10) ⊕ Unit)

/-- The equations of the stage with known columns `0, …, kn`. -/
def KM (kn : ℕ) (e : (Fin 10 × Fin 7 × Fin 7) ⊕ (Fin 7 × Fin 7)) (v : KU) : ℤ :=
  match e, v with
  | Sum.inl (l, i, j), Sum.inl (b, j') => if i.val ≤ kn ∧ j' = j then QZ l i b else 0
  | Sum.inl (l, i, j), Sum.inr (Sum.inl (l', k)) => if i.val ≤ kn ∧ l' = l then -QZ k i j else 0
  | Sum.inl _, Sum.inr (Sum.inr _) => 0
  | Sum.inr (b, j), Sum.inl (b', j') => if j.val ≤ kn ∧ b' = b ∧ j' = j then 1 else 0
  | Sum.inr _, Sum.inr (Sum.inl _) => 0
  | Sum.inr (b, j), Sum.inr (Sum.inr _) => if j.val ≤ kn ∧ b = j then -1 else 0

/-- The target `A[b, j] − δ_bj`. -/
def KT (bj : Fin 7 × Fin 7) (v : KU) : ℤ :=
  match v with
  | Sum.inl ab => if ab = bj then 1 else 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => if bj.1 = bj.2 then -1 else 0

theorem stage1_check : ∀ t ∈ stage1, ∀ v, sdot t.2.1 (fun e => KM 2 e v) = t.2.2 * KT t.1 v := by
  decide +kernel

theorem stage2_check : ∀ t ∈ stage2, ∀ v, sdot t.2.1 (fun e => KM 4 e v) = t.2.2 * KT t.1 v := by
  decide +kernel

theorem stage1_d : ∀ t ∈ stage1, t.2.2 ≠ 0 := by decide +kernel
theorem stage2_d : ∀ t ∈ stage2, t.2.2 ≠ 0 := by decide +kernel

theorem stage1_cover : ∀ b j : Fin 7, j.val = 3 ∨ j.val = 4 → ∃ t ∈ stage1, t.1 = (b, j) := by
  decide +kernel

theorem stage2_cover : ∀ b j : Fin 7, j.val = 5 ∨ j.val = 6 → ∃ t ∈ stage2, t.1 = (b, j) := by
  decide +kernel

/-- **The entry equations along a fixed column.** -/
theorem row_eq {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) {i : Fin 7} (hi : ∀ a, A a i = if a = i then 1 else 0) (l : Fin 10)
    (j : Fin 7) : ∑ b, (QZ l i b : ℂ) * A b j = ∑ k, T l k * (QZ k i j : ℂ) := by
  have h := congrFun (congrFun (hT l) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hi, QC_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [← h]

/-- The values of the unknowns. -/
def ku (A : Matrix (Fin 7) (Fin 7) ℂ) (T : Matrix (Fin 10) (Fin 10) ℂ) : KU → ℂ :=
  Sum.elim (fun bj => A bj.1 bj.2) (Sum.elim (fun lk => T lk.1 lk.2) fun _ => 1)

theorem stage_eqs {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) (kn : ℕ)
    (hk : ∀ i : Fin 7, i.val ≤ kn → ∀ a, A a i = if a = i then 1 else 0) :
    ∀ e, ∑ v, (KM kn e v : ℂ) * ku A T v = 0 := by
  rintro (⟨l, i, j⟩ | ⟨b, j⟩)
  · by_cases hi : i.val ≤ kn
    · have h := row_eq hT (hk i hi) l j
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [KM, ku, Sum.elim_inl, Sum.elim_inr, hi, true_and, Int.cast_ite, Int.cast_zero,
        Int.cast_neg, ite_mul, zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
      simp only [ite_true, Finset.sum_neg_distrib]
      rw [h]
      have e : ∑ y, (QZ y i j : ℂ) * T l y = ∑ k, T l k * (QZ k i j : ℂ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]
      ring
    · simp [KM, hi]
  · by_cases hj : j.val ≤ kn
    · have h := hk j hj b
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [KM, ku, Sum.elim_inl, Sum.elim_inr, hj, true_and, Int.cast_ite, Int.cast_one,
        Int.cast_zero, Int.cast_neg, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
        (by simp)]
      rw [Finset.sum_eq_single j (fun y _ hy => by simp [hy]) (by simp)]
      simp only [and_self, ite_true, Fintype.univ_unit, Finset.sum_singleton, h]
      split_ifs <;> ring
    · simp [KM, hj]

theorem stage_entry {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (kn : ℕ) (hu : ∀ e, ∑ v, (KM kn e v : ℂ) * ku A T v = 0)
    (lst : List ((Fin 7 × Fin 7) × List (((Fin 10 × Fin 7 × Fin 7) ⊕ (Fin 7 × Fin 7)) × ℤ) × ℤ))
    (hc : ∀ t ∈ lst, ∀ v, sdot t.2.1 (fun e => KM kn e v) = t.2.2 * KT t.1 v)
    (hd : ∀ t ∈ lst, t.2.2 ≠ 0) (t) (ht : t ∈ lst) :
    A t.1.1 t.1.2 = if t.1.1 = t.1.2 then 1 else 0 := by
  have h := lin_cert (KM kn) t.2.1 t.2.2 (KT t.1) (hd t ht) (hc t ht) (ku A T) hu
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [KT, ku, Sum.elim_inl, Sum.elim_inr, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_neg, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [Fintype.univ_unit, Finset.sum_singleton, neg_mul, one_mul] at h
  split_ifs at h ⊢ with hbj
  · linear_combination h
  · simpa using h

/-- **The kernel lemma.** A transport fixing `e₀, e₁, e₂` is the identity. -/
theorem kernel_id {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) (h0 : ∀ i : Fin 7, i.val ≤ 2 → ∀ a, A a i = if a = i then 1 else 0) :
    A = 1 := by
  have h1 : ∀ i : Fin 7, i.val ≤ 4 → ∀ a, A a i = if a = i then 1 else 0 := by
    intro i hi a
    by_cases h2 : i.val ≤ 2
    · exact h0 i h2 a
    · obtain ⟨t, ht, hti⟩ := stage1_cover a i (by omega)
      have := stage_entry 2 (stage_eqs hT 2 h0) stage1 stage1_check stage1_d t ht
      rw [hti] at this
      exact this
  ext a i
  rw [Matrix.one_apply]
  by_cases h4 : i.val ≤ 4
  · exact h1 i h4 a
  · obtain ⟨t, ht, hti⟩ := stage2_cover a i (by omega)
    have := stage_entry 4 (stage_eqs hT 4 h1) stage2 stage2_check stage2_d t ht
    rw [hti] at this
    exact this

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.kernel_id
