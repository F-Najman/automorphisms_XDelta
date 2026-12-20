import Paper60.OpusBases.T1R32.Dimension

/-! # T₁₁ on the two diamond eigenspaces of S₂(Γ_Δ(69)), Table 1 row 32

`SX` is the space of weight-two cusp forms on Γ_Δ(69), Δ = ⟨−1, 44⟩, `delta` = ⟨2⟩, and `T11X` is
Tau Ceti's T₁₁ restricted to it (`heckeH` of `IndependentWork.HeckeInclusion`). By Tau Ceti's Γ₁
formula `qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime`,
aₙ(T₁₁f) = a₁₁ₙ(f) whenever 11 ∤ n (`coeffX_T11X`); all samples used below are prime to 11.

The seven plus forms (`X69.y`, coordinates of S₂(Γ₀(69))) and the six minus forms (`W₁F₁, W₁F₂₃,
W₃F₁, W₃F₂₃, U₃(W₁F₁), U₃(W₁F₂₃)`) are independent on their sample coefficients; since
dim S₂(Γ_Δ(69)) ≤ 13 (`finrank_SX_le`) they span the δ = 1 and δ = −1 eigenspaces
(`mem_Wp_of_delta`, `mem_Wm_of_delta`). Comparing sample coefficients (q¹ … q⁷ for the plus
forms, q¹, q², q³, q⁴, q⁶, q⁸ for the minus forms) with `Samples` gives

* `T11X_plusPiece`: T₁₁ acts on the plus coordinates by `Plus.heckeMat` (4 on y₀ = 69a), which
  satisfies (M − 4)(M² + 6M + 4) = 0, so `T11X_plus`: `(T₁₁ − 4)(T₁₁² + 6T₁₁ + 4) = 0` on δ = 1;
* `T11X_minusPiece`: T₁₁ kills the minus forms, so `T11X_minus`: `T₁₁ = 0` on δ = −1.

`cusp_tests` restates both in the polynomial form used by the FLT companion
(`OpusFour.CuspTests 69 X0Batch.Cover69.Da Row32.d2 11 ((X − 4)(X² + 6X + 4)) X`). -/

namespace Paper60.OpusBases.T1R32

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] finiteDimensional_SX

/-- T₁₁ on S₂(Γ_Δ(69)). -/
def T11X : Module.End ℂ SX := heckeH gamma1_le_r32 r32_le_gamma0 11

/-- **aₙ(T₁₁f) = a₁₁ₙ(f) for 11 ∤ n.** -/
theorem coeffX_T11X (f : SX) (m : ℕ) (hm : ¬ 11 ∣ m) :
    coeffX m (T11X f) = coeffX (11 * m) f := by
  rw [T11X, coeffX_heckeH 11 (by norm_num)]
  simp [hm]

theorem delta_T11X (f : SX) : delta (T11X f) = T11X (delta f) :=
  diamondH_heckeH OpusFour.Row32.d2 11 f

/-! ### Sample inversion -/

private theorem coeffs_zero_of_samples {n : ℕ} (P Q : Fin n → Fin n → ℂ) (s : ℂ) (hs : s ≠ 0)
    (hPQ : ∀ i j, ∑ k, P i k * Q k j = if i = j then s else 0) (c : Fin n → ℂ)
    (h : ∀ k, ∑ i, c i * P i k = 0) : c = 0 := by
  funext j
  have hz : ∑ k, (∑ i, c i * P i k) * Q k j = 0 := by simp [h]
  simp only [Finset.sum_mul, mul_assoc] at hz
  rw [Finset.sum_comm] at hz
  simp only [← Finset.mul_sum, hPQ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hz
  exact (mul_eq_zero.mp hz).resolve_right hs

/-- The span of the seven plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the six minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 7 → ℂ)
    (h : ∀ k, coeffX (X69.ySample k) (∑ i, c i • plusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (X69.jy i (X69.ySample k) : ℂ))
    (fun k j => (X69.yInv k j : ℂ)) 4 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (X69.yCheck i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_plusPiece _ _ (X69.ySample_lt k)] using e

private theorem minus_coeffs_zero (c : Fin 6 → ℂ)
    (h : ∀ k, coeffX (Minus.sample k) (∑ i, c i • minusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Minus.jet i (Minus.sample k) : ℂ))
    (fun k j => (Minus.sampleInv k j : ℂ)) 54 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (Minus.independent_samples i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    have hk : Minus.sample k ≤ 100 := (Minus.sample_le k).trans (by norm_num)
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_minusPiece _ _ hk] using e

theorem plus_independent : LinearIndependent ℂ plusPiece := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := plus_coeffs_zero c fun k => by rw [hc, map_zero]
  exact fun j => congrFun h0 j

theorem minus_independent : LinearIndependent ℂ minusPiece := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := minus_coeffs_zero c fun k => by rw [hc, map_zero]
  exact fun j => congrFun h0 j

private theorem eq_zero_of_plus_samples {v : SX} (hv : v ∈ Wp)
    (h : ∀ k, coeffX (X69.ySample k) v = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  rw [plus_coeffs_zero c h]
  simp

private theorem eq_zero_of_minus_samples {v : SX} (hv : v ∈ Wm)
    (h : ∀ k, coeffX (Minus.sample k) v = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  rw [minus_coeffs_zero c h]
  simp

/-! ### The eigenspaces are the two spans -/

private theorem delta_of_mem_Wp {v : SX} (hv : v ∈ Wp) : delta v = v := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  simp only [map_sum, map_smul, delta_plusPiece, one_smul]

private theorem delta_of_mem_Wm {v : SX} (hv : v ∈ Wm) : delta v = -v := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  simp only [map_sum, map_smul, delta_minusPiece, neg_one_smul, smul_neg, Finset.sum_neg_distrib]

private theorem two_smul_eq_zero {v : SX} (h : (2 : ℂ) • v = 0) : v = 0 :=
  (smul_eq_zero.mp h).resolve_left two_ne_zero

private theorem disjoint_W : Disjoint Wp Wm := by
  rw [Submodule.disjoint_def]
  intro v hp hm
  have h1 := delta_of_mem_Wp hp
  rw [delta_of_mem_Wm hm] at h1
  apply two_smul_eq_zero
  rw [two_smul]
  nth_rewrite 1 [← h1]
  exact neg_add_cancel v

private theorem sup_W : Wp ⊔ Wm = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq Wp Wm
  rw [disjoint_iff.mp disjoint_W, finrank_bot, add_zero,
    finrank_span_eq_card plus_independent, finrank_span_eq_card minus_independent,
    Fintype.card_fin, Fintype.card_fin] at h
  have hle := Submodule.finrank_le (Wp ⊔ Wm)
  have h13 := finrank_SX_le
  omega

/-- **The δ = 1 eigenspace is spanned by the seven plus forms**, i.e. it is S₂(Γ₀(69)). -/
theorem mem_Wp_of_delta {f : SX} (hf : delta f = f) : f ∈ Wp := by
  obtain ⟨p, hp, m, hm, rfl⟩ := Submodule.mem_sup.mp (sup_W ▸ Submodule.mem_top (x := f))
  rw [map_add, delta_of_mem_Wp hp, delta_of_mem_Wm hm] at hf
  have hm0 : m = 0 := by
    apply two_smul_eq_zero
    rw [two_smul]
    have : -m = m := add_left_cancel hf
    nth_rewrite 1 [← this]
    exact neg_add_cancel m
  rw [hm0, add_zero]
  exact hp

/-- **The δ = −1 eigenspace is spanned by the six minus forms.** -/
theorem mem_Wm_of_delta {f : SX} (hf : delta f = -f) : f ∈ Wm := by
  obtain ⟨p, hp, m, hm, rfl⟩ := Submodule.mem_sup.mp (sup_W ▸ Submodule.mem_top (x := f))
  rw [map_add, delta_of_mem_Wp hp, delta_of_mem_Wm hm, neg_add] at hf
  have hp0 : p = 0 := by
    apply two_smul_eq_zero
    rw [two_smul]
    have : p = -p := add_right_cancel hf
    nth_rewrite 2 [this]
    exact add_neg_cancel p
  rw [hp0, zero_add]
  exact hm

/-! ### T₁₁ on the two bases -/

/-- **T₁₁ on the plus coordinates**: `T₁₁ yᵢ = ∑ⱼ heckeMat j i • yⱼ`. -/
theorem T11X_plusPiece (i : Fin 7) :
    T11X (plusPiece i) = ∑ j, (Plus.heckeMat j i : ℂ) • plusPiece j := by
  have hmem1 : T11X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T11X, delta_plusPiece, one_smul])
  have hmem2 : ∑ j, (Plus.heckeMat j i : ℂ) • plusPiece j ∈ Wp :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T11X _ _ (Plus.sample_coprime k),
    coeffX_plusPiece _ _ (Plus.sample_bound k), map_sum]
  simp only [map_smul, smul_eq_mul, coeffX_plusPiece _ _ (X69.ySample_lt k)]
  have e := congrArg (Int.cast : ℤ → ℂ) (Plus.hecke_samples i k)
  push_cast at e
  exact e.symm

/-- **T₁₁ kills the minus forms.** -/
theorem T11X_minusPiece (i : Fin 6) : T11X (minusPiece i) = 0 := by
  have hmem : T11X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T11X, delta_minusPiece, neg_one_smul, map_neg])
  apply eq_zero_of_minus_samples hmem
  intro k
  have hk : 11 * Minus.sample k ≤ 100 := by
    have := Minus.sample_le k
    omega
  rw [coeffX_T11X _ _ (Minus.sample_coprime k), coeffX_minusPiece _ _ hk,
    Minus.hecke_samples i k, Int.cast_zero]

/-! ### The annihilators -/

/-- Powers of T₁₁ on the plus coordinates. -/
theorem T11X_pow_plusPiece (k : Fin 4) :
    ∀ i : Fin 7, (T11X ^ (k : ℕ)) (plusPiece i) =
      ∑ j, (Plus.heckePow k j i : ℂ) • plusPiece j := by
  induction k using Fin.induction with
  | zero =>
    intro i
    rw [Fin.val_zero, pow_zero, one_apply_eq_self]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Plus.heckePow_zero j i, hj]) (by simp)]
    simp [Plus.heckePow_zero i i]
  | succ k ih =>
    intro i
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, mul_apply_eq_comp, T11X_plusPiece, map_sum]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Plus.heckePow_succ k j i]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- A polynomial `∑ₖ cₖ X^k` in an operator `T` kills a family on which `T^k` acts by the matrices
`Pₖ` if `∑ₖ cₖ Pₖ = 0`. -/
private theorem ann_apply {ι : Type*} [Fintype ι] {n : ℕ} (T : Module.End ℂ SX) (b : ι → SX)
    (c : Fin n → ℤ) (P : Fin n → ι → ι → ℤ)
    (hpow : ∀ (k : Fin n) i, (T ^ (k : ℕ)) (b i) = ∑ j, (P k j i : ℂ) • b j)
    (hann : ∀ i j, ∑ k, c k * P k i j = 0) (i : ι) :
    Polynomial.aeval T (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) (b i) = 0 := by
  have hk (k : Fin n) : Polynomial.aeval T (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) (b i) =
      ∑ j, ((c k * P k j i : ℤ) : ℂ) • b j := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, mul_apply_eq_comp, hpow,
      algebraMap_int_eq, eq_intCast, intCast_apply_eq_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    push_cast
    rfl
  rw [map_sum, LinearMap.sum_apply]
  simp only [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_smul, ← Int.cast_sum, hann j i, Int.cast_zero, zero_smul]

/-- The polynomial of the plus test, with the coefficients `Plus.annCoeff`. -/
theorem plus_poly : ((Polynomial.X - 4) * (Polynomial.X ^ 2 + 6 * Polynomial.X + 4) :
    Polynomial ℤ) = ∑ k : Fin 4, Polynomial.C (Plus.annCoeff k) * Polynomial.X ^ (k : ℕ) := by
  simp only [Fin.sum_univ_four, Plus.annCoeff, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, map_neg, map_one, Polynomial.C_ofNat]
  ring

/-- **`(T₁₁ − 4)(T₁₁² + 6T₁₁ + 4) = 0` on the δ = 1 eigenspace of S₂(Γ_Δ(69)).** -/
theorem T11X_plus : ∀ f : SX, delta f = f →
    Polynomial.aeval T11X ((Polynomial.X - 4) * (Polynomial.X ^ 2 + 6 * Polynomial.X + 4) :
      Polynomial ℤ) f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_delta hf)
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, plus_poly,
    ann_apply T11X plusPiece Plus.annCoeff Plus.heckePow T11X_pow_plusPiece Plus.annihilator i,
    smul_zero]

/-- **`T₁₁ = 0` on the δ = −1 eigenspace of S₂(Γ_Δ(69)).** -/
theorem T11X_minus : ∀ f : SX, delta f = -f → T11X f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_delta hf)
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, T11X_minusPiece, smul_zero]

/-- **The two Hecke tests at 11**, in the polynomial form of the companion's `CuspTests`, for the
native operators `diamondH … ⟨2⟩` and `heckeH … 11` on S₂(Γ_Δ(69)). -/
theorem cusp_tests :
    let D := diamondH (gamma1_le_gammaDelta 69 X0Batch.Cover69.Da)
      (gammaDelta_le_gamma0 69 X0Batch.Cover69.Da) OpusFour.Row32.d2
    let T := heckeH (gamma1_le_gammaDelta 69 X0Batch.Cover69.Da)
      (gammaDelta_le_gamma0 69 X0Batch.Cover69.Da) 11
    (∀ f, D f = f → Polynomial.aeval T
        ((Polynomial.X - 4) * (Polynomial.X ^ 2 + 6 * Polynomial.X + 4) : Polynomial ℤ) f = 0) ∧
      (∀ f, D f = -f → Polynomial.aeval T (Polynomial.X : Polynomial ℤ) f = 0) := by
  have hT : heckeH (gamma1_le_gammaDelta 69 X0Batch.Cover69.Da)
      (gammaDelta_le_gamma0 69 X0Batch.Cover69.Da) 11 = T11X := rfl
  have hD : diamondH (gamma1_le_gammaDelta 69 X0Batch.Cover69.Da)
      (gammaDelta_le_gamma0 69 X0Batch.Cover69.Da) OpusFour.Row32.d2 = delta := rfl
  simp only [hT, hD]
  refine ⟨T11X_plus, fun f hf ↦ ?_⟩
  rw [Polynomial.aeval_X]
  exact T11X_minus f hf

end

end Paper60.OpusBases.T1R32

#print axioms Paper60.OpusBases.T1R32.mem_Wp_of_delta
#print axioms Paper60.OpusBases.T1R32.mem_Wm_of_delta
#print axioms Paper60.OpusBases.T1R32.T11X_plusPiece
#print axioms Paper60.OpusBases.T1R32.T11X_minusPiece
#print axioms Paper60.OpusBases.T1R32.T11X_plus
#print axioms Paper60.OpusBases.T1R32.T11X_minus
#print axioms Paper60.OpusBases.T1R32.cusp_tests
