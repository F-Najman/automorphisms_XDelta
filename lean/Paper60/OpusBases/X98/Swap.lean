import Paper60.OpusBases.X98.SwapData
import Paper60.OpusBases.X98.Kern

/-! # No transport swaps `P₂` and `P₃` while fixing `P₀`

A transport `A` whose first three columns are `ev5 (uZ i)` (the columns of `5G`, `G` the
projectivity of `F₃` fixing `e₀, P₀, P₁` and swapping `P₂, P₃` up to sign) would satisfy the
entry equations of rows `0, 1, 2` of `Aᵀ QC_l A = Σₖ T_lk QC_k`; the combination `swapLam` of these
linear equations reads `swapD = 0` (`no_swap`). -/

namespace Paper60.OpusBases.X98

open Matrix Finset

/-- `Σ_{(e, c) ∈ l} c · f e` in `ℤ[√5]`. -/
def sdot5 {κ : Type*} (l : List (κ × Z5)) (f : κ → Z5) : Z5 := (l.map fun p => p.2 * f p.1).sum

theorem sum_sdot5 {ι κ : Type*} [Fintype ι] (M : κ → ι → Z5) (u : ι → ℂ) (l : List (κ × Z5))
    (hu : ∀ e, ∑ v, ev5 (M e v) * u v = 0) :
    ∑ v, ev5 (sdot5 l (fun e => M e v)) * u v = 0 := by
  induction l with
  | nil => simp [sdot5]
  | cons p l ih =>
    have e (v : ι) : sdot5 (p :: l) (fun e => M e v) = p.2 * M p.1 v + sdot5 l (fun e => M e v) := by
      simp [sdot5]
    simp only [e, map_add, map_mul, add_mul, Finset.sum_add_distrib, ih, add_zero]
    simp only [mul_assoc, ← Finset.mul_sum, hu, mul_zero]

/-- The embedding of the row indices. -/
def c3 (i : Fin 3) : Fin 7 := Fin.castLE (by norm_num) i

/-- `w l i b = (uZ iᵀ QZ_l)_b`. -/
def wZ (l : Fin 10) (i : Fin 3) (b : Fin 7) : Z5 := ∑ a, uZ i a * (QZ l a b : Z5)

/-- The equations. -/
def SKM (e : (Fin 10 × Fin 3 × Fin 7) ⊕ (Fin 7 × Fin 3)) (v : KU) : Z5 :=
  match e, v with
  | Sum.inl (l, i, j), Sum.inl (b, j') => if j' = j then wZ l i b else 0
  | Sum.inl (l, i, j), Sum.inr (Sum.inl (l', k)) => if l' = l then -(QZ k (c3 i) j : Z5) else 0
  | Sum.inl _, Sum.inr (Sum.inr _) => 0
  | Sum.inr (b, j), Sum.inl (b', j') => if b' = b ∧ j' = c3 j then 1 else 0
  | Sum.inr _, Sum.inr (Sum.inl _) => 0
  | Sum.inr (b, j), Sum.inr (Sum.inr _) => -uZ j b

/-- The target `swapD · 1`. -/
def swapTg (v : KU) : Z5 :=
  match v with
  | Sum.inr (Sum.inr _) => swapD
  | _ => 0

theorem swap_check : ∀ v, sdot5 swapLam (fun e => SKM e v) = swapTg v := by decide +kernel

theorem swapD_ne : swapD ≠ 0 := by decide

theorem ev5_int (z : ℤ) : ev5 (z : Z5) = (z : ℂ) := map_intCast ev5 z

/-- **No transport has the columns `uZ`.** -/
theorem no_swap {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) (hcol : ∀ (i : Fin 3) (a : Fin 7), A a (c3 i) = ev5 (uZ i a)) : False := by
  have hu : ∀ e, ∑ v, ev5 (SKM e v) * ku A T v = 0 := by
    rintro (⟨l, i, j⟩ | ⟨b, j⟩)
    · have h := congrFun (congrFun (hT l) (c3 i)) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, QC_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul] at h
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [SKM, ku, Sum.elim_inl, Sum.elim_inr, apply_ite ev5, map_zero, map_neg, ite_mul,
        zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
      simp only [ite_true, Finset.sum_neg_distrib, ev5_int]
      have e1 : ∑ b, ev5 (wZ l i b) * A b j =
          ∑ b, (∑ a, ev5 (uZ i a) * (QZ l a b : ℂ)) * A b j := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [wZ, map_sum, map_mul, ev5_int]
      rw [e1, h]
      have e3 : ∑ y, (QZ y (c3 i) j : ℂ) * T l y = ∑ k, T l k * (QZ k (c3 i) j : ℂ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e3]
      ring
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [SKM, ku, Sum.elim_inl, Sum.elim_inr, apply_ite ev5, map_zero, map_one, map_neg,
        ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
        (by simp)]
      rw [Finset.sum_eq_single (c3 j) (fun y _ hy => by simp [hy]) (by simp)]
      simp only [and_self, ite_true, Fintype.univ_unit, Finset.sum_singleton, mul_one, hcol]
      ring
  have h := sum_sdot5 SKM (ku A T) swapLam hu
  simp only [swap_check] at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [swapTg, map_zero, zero_mul, Finset.sum_const_zero, zero_add, ku, Sum.elim_inr,
    Fintype.univ_unit, Finset.sum_singleton, mul_one] at h
  exact ev5_ne swapD_ne h

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.no_swap
