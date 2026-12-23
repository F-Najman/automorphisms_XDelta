import Paper60.OpusFour.Row29.DimensionX
import Paper60.OpusFour.Row29.Samples
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # T₁₃ on the two diamond eigenspaces, Table 1 row 29

Port of `Table1Row21/Hecke.lean`. `SX` is the space of weight-two cusp forms on Γ_Δ(60),
Δ = ⟨−1, 43, 11⟩ = ker (60/·), `delta` = ⟨13⟩, and `T13X` is Tau Ceti's T₁₃ restricted to it.
Since 13 ∉ Δ, ⟨13⟩ = δ on SX and aₙ(T₁₃f) = a₁₃ₙ(f) + 13·[13 ∣ n]·a_{n/13}(δf).

The seven plus and eight minus eta quotients are independent on their sample coefficients; since
dim S₂(Γ_Δ(60)) ≤ 15 (`DimX.finrank_SX_le`) they span the δ = 1 and δ = −1 eigenspaces. Comparing
sample coefficients (up to q^117) with `Samples` gives

* `T13X_plusPiece`: T₁₃ acts on the plus basis by the integer matrix `Plus.heckeMat`, whose square
  is 4, so `T13X_plus`: T₁₃² = 4 on δ = 1;
* `T13X_minus`: T₁₃ = 0 on δ = −1. -/

namespace Paper60.OpusFour.Row29

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] DimX.finiteDimensional_SX

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(60)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 60) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_row29)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- T₁₃ on S₂(Γ_Δ(60)). -/
def T13X : Module.End ℂ SX := heckeH gamma1_le_row29 row29_le_gamma0 13

theorem coeffX_heckeH (q : ℕ) [NeZero q] (hq : q.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_row29 row29_le_gamma0 q f) = coeffX (q * m) f +
      if q ∣ m then (q : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 q (resH gamma1_le_row29 f) : ℍ → ℂ)).coeff (m / q) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_row29 (heckeH gamma1_le_row29 row29_le_gamma0 q f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row29 f : ℍ → ℂ)).coeff (q * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hq
    (resH gamma1_le_row29 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- ⟨13⟩ is the relative diamond δ on S₂(Γ_Δ(60)). -/
theorem diamond_p (f : SX) :
    diamondOpCuspNat 2 13 (resH gamma1_le_row29 f) = resH gamma1_le_row29 (delta f) := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 13 60), delta, resH_diamondH]
  rfl

theorem coeffX_T13X (f : SX) (m : ℕ) :
    coeffX m (T13X f) = coeffX (13 * m) f +
      if 13 ∣ m then 13 * coeffX (m / 13) (delta f) else 0 := by
  rw [T13X, coeffX_heckeH 13 (by norm_num), diamond_p]
  rfl

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(60)). -/
theorem diamondH_heckeH (e : (ZMod 60)ˣ) (q : ℕ) [NeZero q] (f : SX) :
    diamondH gamma1_le_row29 row29_le_gamma0 e (heckeH gamma1_le_row29 row29_le_gamma0 q f) =
      heckeH gamma1_le_row29 row29_le_gamma0 q (diamondH gamma1_le_row29 row29_le_gamma0 e f) := by
  apply resH_injective gamma1_le_row29
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 q e).eq _).symm

theorem delta_T13X (f : SX) : delta (T13X f) = T13X (delta f) := diamondH_heckeH d13 13 f

/-! ### Coefficients of the eta quotients -/

theorem coeffX_plusPiece (i : Fin 7) (n : Fin 118) :
    coeffX n (plusPiece i) = (Plus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_plusPiece, PowerSeries.coeff_map, plusJet_coeff i n]
  rfl

theorem coeffX_minusPiece (i : Fin 8) (n : Fin 118) :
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

/-- The span of the seven plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the eight minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 7 → ℂ)
    (h : ∀ k, coeffX (Plus.sample k) (∑ i, c i • plusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Plus.jet i (Plus.sample k) : ℂ))
    (fun k j => (Plus.sampleInv k j : ℂ)) 3 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (Plus.independent_samples i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_plusPiece] using e

private theorem minus_coeffs_zero (c : Fin 8 → ℂ)
    (h : ∀ k, coeffX (Minus.sample k) (∑ i, c i • minusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Minus.jet i (Minus.sample k) : ℂ))
    (fun k j => (Minus.sampleInv k j : ℂ)) 30 (by norm_num) (fun i j => ?_) c (fun k => ?_)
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
    Fintype.card_fin, Fintype.card_fin] at h
  have hle := Submodule.finrank_le (Wp ⊔ Wm)
  have h7 := DimX.finrank_SX_le
  omega

/-- **The δ = 1 eigenspace is spanned by the seven plus eta quotients.** -/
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

/-- **The δ = −1 eigenspace is spanned by the eight minus eta quotients.** -/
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

/-! ### T₁₃ on the two bases -/

private theorem coeffX_T13X_sample (b : SX) (jet : Fin 118 → ℤ) (e : ℤ)
    (hb : ∀ n : Fin 118, coeffX n b = (jet n : ℂ)) (hδ : delta b = (e : ℂ) • b) (n : ℕ)
    (hn : 13 * n < 118) :
    coeffX n (T13X b) =
      ((jet ⟨13 * n, hn⟩ + if 13 ∣ n then e * 13 * jet (Fin.ofNat 118 (n / 13)) else 0 : ℤ) :
        ℂ) := by
  have h1 : coeffX (13 * n) b = (jet ⟨13 * n, hn⟩ : ℂ) := hb ⟨13 * n, hn⟩
  rw [coeffX_T13X, h1, hδ]
  split_ifs with hp
  · have h2 : coeffX (n / 13) b = (jet (Fin.ofNat 118 (n / 13)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [map_smul, smul_eq_mul, h2]
    push_cast
    ring
  · simp

/-- **T₁₃ on the plus basis**: `T₁₃ fᵢ = ∑ⱼ heckeMat j i • fⱼ`. -/
theorem T13X_plusPiece (i : Fin 7) :
    T13X (plusPiece i) = ∑ j, (Plus.heckeMat j i : ℂ) • plusPiece j := by
  have hmem1 : T13X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T13X, delta_plusPiece, one_smul])
  have hmem2 : ∑ j, (Plus.heckeMat j i : ℂ) • plusPiece j ∈ Wp :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T13X_sample _ (Plus.jet i) 1 (coeffX_plusPiece i)
    (by rw [delta_plusPiece]; norm_num) _ (Plus.sample_bound k), map_sum]
  simp only [map_smul, smul_eq_mul, coeffX_plusPiece]
  have e := Plus.hecke_samples i k
  simp only [Plus.atP, Plus.sample_bound k, ↓reduceDIte] at e
  rw [show (1 : ℤ) * 13 = 13 by norm_num, ← e]
  push_cast
  rfl

theorem T13X_minusPiece (i : Fin 8) : T13X (minusPiece i) = (0 : ℂ) • minusPiece i := by
  have hmem1 : T13X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T13X, delta_minusPiece, neg_one_smul, map_neg])
  have hmem2 : (0 : ℂ) • minusPiece i ∈ Wm :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_minus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T13X_sample _ (Minus.jet i) (-1) (coeffX_minusPiece i)
    (by rw [delta_minusPiece]; norm_num) _ (Minus.sample_bound k), map_smul, smul_eq_mul,
    coeffX_minusPiece]
  have e := Minus.hecke_samples i k
  simp only [Minus.atP, Minus.sample_bound k, ↓reduceDIte] at e
  rw [show (-1 : ℤ) * 13 = -13 by norm_num, ← e]
  push_cast
  ring

/-- T₁₃² = 4 on the plus basis. -/
theorem T13X_sq_plusPiece (i : Fin 7) : T13X (T13X (plusPiece i)) = (4 : ℂ) • plusPiece i := by
  rw [T13X_plusPiece, map_sum]
  simp only [map_smul, T13X_plusPiece, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h (l : Fin 7) : ∑ j, ((Plus.heckeMat j i : ℂ) * (Plus.heckeMat l j : ℂ)) • plusPiece l =
      ((if l = i then 4 else 0 : ℤ) : ℂ) • plusPiece l := by
    rw [← Finset.sum_smul, ← Plus.heckeMat_sq l i]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp only [h]
  rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp

/-- **T₁₃² = 4 on the δ = 1 eigenspace of S₂(Γ_Δ(60)).** -/
theorem T13X_plus : ∀ f : SX, delta f = f → T13X (T13X f) = (4 : ℂ) • f := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_delta hf)
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, T13X_sq_plusPiece, smul_comm]

/-- **T₁₃ = 0 on the δ = −1 eigenspace of S₂(Γ_Δ(60)).** -/
theorem T13X_minus : ∀ f : SX, delta f = -f → T13X f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_delta hf)
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, T13X_minusPiece, zero_smul, smul_zero]

end
end Paper60.OpusFour.Row29

#print axioms Paper60.OpusFour.Row29.T13X_plusPiece
#print axioms Paper60.OpusFour.Row29.T13X_plus
#print axioms Paper60.OpusFour.Row29.T13X_minus
