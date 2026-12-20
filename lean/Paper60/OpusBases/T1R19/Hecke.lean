import Paper60.OpusBases.T1R19.Dimension
import Paper60.OpusBases.T1R19.Samples
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # T₃ on the two diamond eigenspaces of S₂(Γ_Δ(44)), Table 1 row 19

`SX` is the space of weight-two cusp forms on Γ_Δ(44), Δ = ⟨−1, 7⟩, `delta` = ⟨3⟩, and `T3X` is
Tau Ceti's T₃ restricted to it (`heckeH` of `IndependentWork.HeckeInclusion`). Since 3 ∉ Δ,
⟨3⟩ = δ on SX and aₙ(T₃f) = a₃ₙ(f) + 3·[3 ∣ n]·a_{n/3}(δf) (`coeffX_T3X`, from Tau Ceti's Γ₁
formula `qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime`).

The four plus forms (`X44.base`, the basis of S₂(Γ₀(44))) and the four minus eta quotients are
independent on their sample coefficients; since dim S₂(Γ_Δ(44)) ≤ 8 (`finrank_SX_le`) they span
the δ = 1 and δ = −1 eigenspaces (`mem_Wp_of_delta`, `mem_Wm_of_delta`). Comparing sample
coefficients (up to q¹² for the plus forms, q¹⁸ for the minus forms) with `Samples` gives

* `T3X_plusPiece`: T₃ acts on the plus basis by `Plus.heckeMat` = diag(−1, −1, −1, 1)
  (11a has a₃ = −1, 44a has a₃ = 1), which satisfies (M − 1)(M + 1) = 0, so `T3X_plus`:
  `(T₃ − 1)(T₃ + 1) = 0` on δ = 1;
* `T3X_minusPiece`: T₃ acts on the minus basis by `Minus.heckeMat`, whose square is −3, so
  `T3X_minus`: `T₃² + 3 = 0` on δ = −1.

`cusp_tests` restates both in the polynomial form used by the FLT companion
(`OpusFour.CuspTests 44 Ramified44.Da Row19.u3 3 ((X − 1)(X + 1)) (X² + 3)`). -/

namespace Paper60.OpusBases.T1R19

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] finiteDimensional_SX

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(44)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 44) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_r19)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- T₃ on S₂(Γ_Δ(44)). -/
def T3X : Module.End ℂ SX := heckeH gamma1_le_r19 r19_le_gamma0 3

theorem coeffX_heckeH (q : ℕ) [NeZero q] (hq : q.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_r19 r19_le_gamma0 q f) = coeffX (q * m) f +
      if q ∣ m then (q : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 q (resH gamma1_le_r19 f) : ℍ → ℂ)).coeff (m / q) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_r19 (heckeH gamma1_le_r19 r19_le_gamma0 q f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_r19 f : ℍ → ℂ)).coeff (q * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hq
    (resH gamma1_le_r19 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- ⟨3⟩ is the relative diamond δ on S₂(Γ_Δ(44)). -/
theorem diamond_p (f : SX) :
    diamondOpCuspNat 2 3 (resH gamma1_le_r19 f) = resH gamma1_le_r19 (delta f) := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 3 44), delta, resH_diamondH]
  rfl

theorem coeffX_T3X (f : SX) (m : ℕ) :
    coeffX m (T3X f) = coeffX (3 * m) f +
      if 3 ∣ m then 3 * coeffX (m / 3) (delta f) else 0 := by
  rw [T3X, coeffX_heckeH 3 (by norm_num), diamond_p]
  rfl

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(44)). -/
theorem diamondH_heckeH (e : (ZMod 44)ˣ) (q : ℕ) [NeZero q] (f : SX) :
    diamondH gamma1_le_r19 r19_le_gamma0 e (heckeH gamma1_le_r19 r19_le_gamma0 q f) =
      heckeH gamma1_le_r19 r19_le_gamma0 q (diamondH gamma1_le_r19 r19_le_gamma0 e f) := by
  apply resH_injective gamma1_le_r19
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 q e).eq _).symm

theorem delta_T3X (f : SX) : delta (T3X f) = T3X (delta f) := diamondH_heckeH d3 3 f

/-! ### Coefficients of the two families -/

theorem coeffX_plusPiece (i : Fin 4) (n : Fin 37) :
    coeffX n (plusPiece i) = (Plus.jet i n : ℂ) := by
  rw [coeffX_apply]
  exact coeff_plusPiece i n n.2

theorem coeffX_minusPiece (i : Fin 4) (n : Fin 19) :
    coeffX n (minusPiece i) = (Minus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_minusPiece, PowerSeries.coeff_map, minusJet_coeff i n]
  rfl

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

/-- The span of the four plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the four minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 4 → ℂ)
    (h : ∀ k, coeffX (Plus.sample k) (∑ i, c i • plusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Plus.jet i (Plus.sample k) : ℂ))
    (fun k j => (Plus.sampleInv k j : ℂ)) 2 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (Plus.independent_samples i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_plusPiece] using e

private theorem minus_coeffs_zero (c : Fin 4 → ℂ)
    (h : ∀ k, coeffX (Minus.sample k) (∑ i, c i • minusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Minus.jet i (Minus.sample k) : ℂ))
    (fun k j => (Minus.sampleInv k j : ℂ)) 4 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (Minus.independent_samples i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_minusPiece] using e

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
    (h : ∀ k, coeffX (Plus.sample k) v = 0) : v = 0 := by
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
    Fintype.card_fin] at h
  have hle := Submodule.finrank_le (Wp ⊔ Wm)
  have h8 := finrank_SX_le
  omega

/-- **The δ = 1 eigenspace is spanned by the four plus forms**, i.e. it is S₂(Γ₀(44)). -/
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

/-- **The δ = −1 eigenspace is spanned by the four minus eta quotients.** -/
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

/-! ### T₃ on the two bases -/

private theorem coeffX_T3X_sample {K : ℕ} [NeZero K] (b : SX) (jet : Fin K → ℤ) (e : ℤ)
    (hb : ∀ n : Fin K, coeffX n b = (jet n : ℂ)) (hδ : delta b = (e : ℂ) • b) (n : ℕ)
    (hn : 3 * n < K) :
    coeffX n (T3X b) =
      ((jet ⟨3 * n, hn⟩ + if 3 ∣ n then e * 3 * jet (Fin.ofNat K (n / 3)) else 0 : ℤ) :
        ℂ) := by
  have h1 : coeffX (3 * n) b = (jet ⟨3 * n, hn⟩ : ℂ) := hb ⟨3 * n, hn⟩
  rw [coeffX_T3X, h1, hδ]
  split_ifs with hp
  · have h2 : coeffX (n / 3) b = (jet (Fin.ofNat K (n / 3)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [map_smul, smul_eq_mul, h2]
    push_cast
    ring
  · simp

/-- **T₃ on the plus basis**: `T₃ fᵢ = ∑ⱼ heckeMat j i • fⱼ`. -/
theorem T3X_plusPiece (i : Fin 4) :
    T3X (plusPiece i) = ∑ j, (Plus.heckeMat j i : ℂ) • plusPiece j := by
  have hmem1 : T3X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T3X, delta_plusPiece, one_smul])
  have hmem2 : ∑ j, (Plus.heckeMat j i : ℂ) • plusPiece j ∈ Wp :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T3X_sample _ (Plus.jet i) 1 (coeffX_plusPiece i)
    (by rw [delta_plusPiece]; norm_num) _ (Plus.sample_bound k), map_sum]
  simp only [map_smul, smul_eq_mul, coeffX_plusPiece]
  have e := Plus.hecke_samples i k
  simp only [Plus.atP, Plus.sample_bound k, ↓reduceDIte] at e
  rw [show (1 : ℤ) * 3 = 3 by norm_num, ← e]
  push_cast
  rfl

/-- **T₃ on the minus basis**: `T₃ fᵢ = ∑ⱼ heckeMat j i • fⱼ`. -/
theorem T3X_minusPiece (i : Fin 4) :
    T3X (minusPiece i) = ∑ j, (Minus.heckeMat j i : ℂ) • minusPiece j := by
  have hmem1 : T3X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T3X, delta_minusPiece, neg_one_smul, map_neg])
  have hmem2 : ∑ j, (Minus.heckeMat j i : ℂ) • minusPiece j ∈ Wm :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_minus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T3X_sample _ (Minus.jet i) (-1) (coeffX_minusPiece i)
    (by rw [delta_minusPiece]; norm_num) _ (Minus.sample_bound k), map_sum]
  simp only [map_smul, smul_eq_mul, coeffX_minusPiece]
  have e := Minus.hecke_samples i k
  simp only [Minus.atP, Minus.sample_bound k, ↓reduceDIte] at e
  rw [show (-1 : ℤ) * 3 = -3 by norm_num, ← e]
  push_cast
  rfl

/-! ### The annihilators -/

/-- Powers of T₃ on the plus basis. -/
theorem T3X_pow_plusPiece (k : Fin 3) :
    ∀ i : Fin 4, (T3X ^ (k : ℕ)) (plusPiece i) =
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
    rw [Fin.val_succ, pow_succ, mul_apply_eq_comp, T3X_plusPiece, map_sum]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Plus.heckePow_succ k j i]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Powers of T₃ on the minus basis. -/
theorem T3X_pow_minusPiece (k : Fin 3) :
    ∀ i : Fin 4, (T3X ^ (k : ℕ)) (minusPiece i) =
      ∑ j, (Minus.heckePow k j i : ℂ) • minusPiece j := by
  induction k using Fin.induction with
  | zero =>
    intro i
    rw [Fin.val_zero, pow_zero, one_apply_eq_self]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Minus.heckePow_zero j i, hj]) (by simp)]
    simp [Minus.heckePow_zero i i]
  | succ k ih =>
    intro i
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, mul_apply_eq_comp, T3X_minusPiece, map_sum]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Minus.heckePow_succ k j i]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- An operator `∑ₖ cₖ T^k` acting on a family on which `T^k` acts by the matrices `Pₖ` kills the
family if `∑ₖ cₖ Pₖ = 0`. -/
private theorem ann_apply {ι : Type*} [Fintype ι] (b : ι → SX) (c : Fin 3 → ℤ)
    (P : Fin 3 → ι → ι → ℤ)
    (hpow : ∀ (k : Fin 3) i, (T3X ^ (k : ℕ)) (b i) = ∑ j, (P k j i : ℂ) • b j)
    (hann : ∀ i j, ∑ k, c k * P k i j = 0) (i : ι) :
    ((c 0 • T3X ^ 0 + c 1 • T3X ^ 1 + c 2 • T3X ^ 2 : Module.End ℂ SX)) (b i) = 0 := by
  have h0 : (T3X ^ 0) (b i) = ∑ j, (P 0 j i : ℂ) • b j := hpow 0 i
  have h1 : (T3X ^ 1) (b i) = ∑ j, (P 1 j i : ℂ) • b j := hpow 1 i
  have h2 : (T3X ^ 2) (b i) = ∑ j, (P 2 j i : ℂ) • b j := hpow 2 i
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h0, h1, h2]
  simp only [← Int.cast_smul_eq_zsmul ℂ, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib,
    ← add_smul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have e := congrArg (Int.cast : ℤ → ℂ) (hann j i)
  simp only [Fin.sum_univ_three, Int.cast_add, Int.cast_mul, Int.cast_zero] at e
  rw [e, zero_smul]

/-- The plus annihilator kills the plus basis. -/
theorem T3X_ann_plusPiece (i : Fin 4) :
    ((T3X - 1) * (T3X + 1) : Module.End ℂ SX) (plusPiece i) = 0 := by
  have h := ann_apply plusPiece Plus.annCoeff Plus.heckePow T3X_pow_plusPiece Plus.annihilator i
  have c0 : Plus.annCoeff 0 = -1 := rfl
  have c1 : Plus.annCoeff 1 = 0 := rfl
  have c2 : Plus.annCoeff 2 = 1 := rfl
  rw [c0, c1, c2] at h
  have e : ((T3X - 1) * (T3X + 1) : Module.End ℂ SX) =
      (-1 : ℤ) • T3X ^ 0 + (0 : ℤ) • T3X ^ 1 + (1 : ℤ) • T3X ^ 2 := by
    simp only [pow_zero, pow_one, zero_smul, add_zero, one_smul, sq, sub_mul, mul_add,
      mul_one, one_mul]
    abel
  rw [e]
  exact h

/-- The minus annihilator kills the minus basis. -/
theorem T3X_ann_minusPiece (i : Fin 4) :
    (T3X ^ 2 + 3 : Module.End ℂ SX) (minusPiece i) = 0 := by
  have h := ann_apply minusPiece Minus.annCoeff Minus.heckePow T3X_pow_minusPiece
    Minus.annihilator i
  have c0 : Minus.annCoeff 0 = 3 := rfl
  have c1 : Minus.annCoeff 1 = 0 := rfl
  have c2 : Minus.annCoeff 2 = 1 := rfl
  rw [c0, c1, c2] at h
  have e : (T3X ^ 2 + 3 : Module.End ℂ SX) =
      (3 : ℤ) • T3X ^ 0 + (0 : ℤ) • T3X ^ 1 + (1 : ℤ) • T3X ^ 2 := by
    simp only [pow_zero, pow_one, zero_smul, add_zero, one_smul, zsmul_eq_mul, mul_one,
      Int.cast_ofNat]
    rw [add_comm]
  rw [e]
  exact h

/-- **`(T₃ − 1)(T₃ + 1) = 0` on the δ = 1 eigenspace of S₂(Γ_Δ(44)).** -/
theorem T3X_plus : ∀ f : SX, delta f = f → ((T3X - 1) * (T3X + 1) : Module.End ℂ SX) f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_delta hf)
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, T3X_ann_plusPiece, smul_zero]

/-- **`T₃² + 3 = 0` on the δ = −1 eigenspace of S₂(Γ_Δ(44)).** -/
theorem T3X_minus : ∀ f : SX, delta f = -f → (T3X ^ 2 + 3 : Module.End ℂ SX) f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_delta hf)
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, T3X_ann_minusPiece, smul_zero]

/-- **The two Hecke tests at 3**, in the polynomial form of the companion's `CuspTests`, for the
native operators `diamondH … ⟨3⟩` and `heckeH … 3` on S₂(Γ_Δ(44)). -/
theorem cusp_tests :
    let D := diamondH (gamma1_le_gammaDelta 44 Da) (gammaDelta_le_gamma0 44 Da)
      (ZMod.unitOfCoprime 3 (by decide))
    let T := heckeH (gamma1_le_gammaDelta 44 Da) (gammaDelta_le_gamma0 44 Da) 3
    (∀ f, D f = f →
        Polynomial.aeval T ((Polynomial.X - 1) * (Polynomial.X + 1) : Polynomial ℤ) f = 0) ∧
      (∀ f, D f = -f → Polynomial.aeval T (Polynomial.X ^ 2 + 3 : Polynomial ℤ) f = 0) := by
  have hT : heckeH (gamma1_le_gammaDelta 44 Da) (gammaDelta_le_gamma0 44 Da) 3 = T3X := rfl
  have hD : diamondH (gamma1_le_gammaDelta 44 Da) (gammaDelta_le_gamma0 44 Da)
      (ZMod.unitOfCoprime 3 (by decide)) = delta := rfl
  simp only [hT, hD]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · simpa only [map_mul, map_sub, map_add, map_one, Polynomial.aeval_X] using T3X_plus f hf
  · simpa only [map_add, map_pow, map_ofNat, Polynomial.aeval_X] using T3X_minus f hf

end

end Paper60.OpusBases.T1R19

#print axioms Paper60.OpusBases.T1R19.mem_Wp_of_delta
#print axioms Paper60.OpusBases.T1R19.mem_Wm_of_delta
#print axioms Paper60.OpusBases.T1R19.T3X_plusPiece
#print axioms Paper60.OpusBases.T1R19.T3X_minusPiece
#print axioms Paper60.OpusBases.T1R19.T3X_plus
#print axioms Paper60.OpusBases.T1R19.T3X_minus
#print axioms Paper60.OpusBases.T1R19.cusp_tests
