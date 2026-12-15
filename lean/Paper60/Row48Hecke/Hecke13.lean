import Paper60.Row48Hecke.DimensionX
import Paper60.Row48Hecke.FormsEuler
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # The genuine T₁₃ on the two diamond eigenspaces at level 48

`SX` is the space of weight-two cusp forms on Γ_Δ(48) (Table 1, zero-based row 23), `delta` = ⟨13⟩
and `T13X` is Tau Ceti's T₁₃ restricted to it.

* aₙ(T₁₃f) = a₁₃ₙ(f) + 13·[13 ∣ n]·a_{n/13}(⟨13⟩f), and ⟨13⟩ = δ.
* The five plus and eight minus eta quotients are independent on their sample coefficients. Since
  dim S₂(Γ_Δ(48)) ≤ 13 (`DimX.finrank_SX_le`), they span the δ = 1 and δ = −1 eigenspaces.
* T₁₃ commutes with δ. Its matrices on the two bases are those of `Samples48`, compared on the
  sample coefficients, which only involve coefficients up to 104.

`T13X_plus`: T₁₃ = −2 on δ = 1. `T13X_minus`: T₁₃³ = −16 T₁₃ on δ = −1. -/

namespace Paper60.Row48Hecke

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] DimX.finiteDimensional_SX

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(48)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 48) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_row23)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- T₁₃ on S₂(Γ_Δ(48)). -/
def T13X : Module.End ℂ SX := heckeH gamma1_le_row23 row23_le_gamma0 13

theorem coeffX_heckeH (p : ℕ) [NeZero p] (hp : p.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_row23 row23_le_gamma0 p f) = coeffX (p * m) f +
      if p ∣ m then (p : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 p (resH gamma1_le_row23 f) : ℍ → ℂ)).coeff (m / p) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_row23 (heckeH gamma1_le_row23 row23_le_gamma0 p f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row23 f : ℍ → ℂ)).coeff (p * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH gamma1_le_row23 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- ⟨13⟩ on S₂(Γ_Δ(48)) is δ. -/
theorem diamond_thirteen (f : SX) :
    diamondOpCuspNat 2 13 (resH gamma1_le_row23 f) = resH gamma1_le_row23 (delta f) := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 13 48), delta, resH_diamondH]
  rfl

theorem coeffX_T13X (f : SX) (m : ℕ) :
    coeffX m (T13X f) = coeffX (13 * m) f +
      if 13 ∣ m then 13 * coeffX (m / 13) (delta f) else 0 := by
  rw [T13X, coeffX_heckeH 13 (by norm_num), diamond_thirteen]
  rfl

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(48)). -/
theorem diamondH_heckeH (d : (ZMod 48)ˣ) (p : ℕ) [NeZero p] (f : SX) :
    diamondH gamma1_le_row23 row23_le_gamma0 d (heckeH gamma1_le_row23 row23_le_gamma0 p f) =
      heckeH gamma1_le_row23 row23_le_gamma0 p (diamondH gamma1_le_row23 row23_le_gamma0 d f) := by
  apply resH_injective gamma1_le_row23
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 p d).eq _).symm

theorem delta_T13X (f : SX) : delta (T13X f) = T13X (delta f) := diamondH_heckeH d13 13 f

/-! ### Coefficients of the eta quotients -/

theorem coeffX_plusPiece (i : Fin 5) (n : Fin 105) :
    coeffX n (plusPiece i) = (Plus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_plusPiece, PowerSeries.coeff_map, plusJet_coeff i n, plusJet_eq]
  rfl

theorem coeffX_minusPiece (i : Fin 8) (n : Fin 105) :
    coeffX n (minusPiece i) = (Minus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_minusPiece, PowerSeries.coeff_map, minusJet_coeff i n, minusJet_eq]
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

/-- The span of the five plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the eight minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 5 → ℂ)
    (h : ∀ k, coeffX (Plus.sample k) (∑ i, c i • plusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Plus.jet i (Plus.sample k) : ℂ))
    (fun k j => (Plus.sampleInv k j : ℂ)) 4 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (Plus.independent_samples i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_plusPiece] using e

private theorem minus_coeffs_zero (c : Fin 8 → ℂ)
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
    Fintype.card_fin, Fintype.card_fin] at h
  have hle := Submodule.finrank_le (Wp ⊔ Wm)
  have h13 := DimX.finrank_SX_le
  omega

/-- **The δ = 1 eigenspace is spanned by the five plus eta quotients.** -/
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

private theorem coeffX_T13X_sample (b : SX) (jet : Fin 105 → ℤ) (sign : ℤ)
    (hb : ∀ n : Fin 105, coeffX n b = (jet n : ℂ)) (hd : delta b = (sign : ℂ) • b)
    (n : ℕ) (hn : 13 * n < 105) :
    coeffX n (T13X b) =
      ((jet ⟨13 * n, hn⟩ + if 13 ∣ n then sign * 13 * jet (Fin.ofNat 105 (n / 13)) else 0 : ℤ) :
        ℂ) := by
  have h1 : coeffX (13 * n) b = (jet ⟨13 * n, hn⟩ : ℂ) := hb ⟨13 * n, hn⟩
  rw [coeffX_T13X, h1, hd]
  split_ifs with h13
  · have h2 : coeffX (n / 13) b = (jet (Fin.ofNat 105 (n / 13)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [map_smul, smul_eq_mul, h2]
    push_cast
    ring
  · simp

theorem T13X_plusPiece (i : Fin 5) : T13X (plusPiece i) = (-2 : ℂ) • plusPiece i := by
  have hmem1 : T13X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T13X, delta_plusPiece, one_smul])
  have hmem2 : (-2 : ℂ) • plusPiece i ∈ Wp :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T13X_sample _ (Plus.jet i) 1 (coeffX_plusPiece i)
    (by rw [delta_plusPiece, Int.cast_one]) _ (Plus.sample_bound k)]
  have e := congrArg (Int.cast : ℤ → ℂ) (Plus.hecke_samples i k)
  simp only [Plus.atThirteen, Plus.sample_bound k, ↓reduceDIte] at e
  rw [one_mul, ← e, Plus.hecke_scalar]
  push_cast
  rw [map_smul, smul_eq_mul, coeffX_plusPiece]
  simp [Matrix.one_apply, Finset.sum_ite_eq']

theorem T13X_minusPiece (i : Fin 8) :
    T13X (minusPiece i) = ∑ j, (Minus.T13 j i : ℂ) • minusPiece j := by
  have hmem1 : T13X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T13X, delta_minusPiece, neg_one_smul, map_neg])
  have hmem2 : ∑ j, (Minus.T13 j i : ℂ) • minusPiece j ∈ Wm :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_minus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T13X_sample _ (Minus.jet i) (-1) (coeffX_minusPiece i)
    (by rw [delta_minusPiece]; push_cast; rfl) _ (Minus.sample_bound k), map_sum]
  have e := congrArg (Int.cast : ℤ → ℂ) (Minus.hecke_samples i k)
  simp only [Minus.atThirteen, Minus.sample_bound k, ↓reduceDIte] at e
  rw [show ((-1 : ℤ) * 13) = -13 by norm_num, ← e]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, coeffX_minusPiece]

/-- **T₁₃ = −2 on the δ = 1 eigenspace of S₂(Γ_Δ(48)).** -/
theorem T13X_plus : ∀ f : SX, delta f = f → T13X f = (-2 : ℂ) • f := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_delta hf)
  simp only [map_sum, map_smul, T13X_plusPiece, smul_comm (c _) (-2 : ℂ), Finset.smul_sum]

/-- **T₁₃³ = −16 T₁₃ on the δ = −1 eigenspace of S₂(Γ_Δ(48)).** -/
theorem T13X_minus : ∀ f : SX, delta f = -f →
    T13X (T13X (T13X f)) = (-16 : ℂ) • T13X f := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_delta hf)
  have hcube (i : Fin 8) : T13X (T13X (T13X (minusPiece i))) = (-16 : ℂ) • T13X (minusPiece i) := by
    have hlin (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℂ)
        (hM : ∀ j, T13X (minusPiece j) = ∑ l, (M l j : ℂ) • minusPiece l) :
        T13X (∑ j, v j • minusPiece j) = ∑ l, (∑ j, (M l j : ℂ) * v j) • minusPiece l := by
      simp only [map_sum, map_smul, hM, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    have h1 : T13X (minusPiece i) = ∑ j, ((Minus.T13 j i : ℂ)) • minusPiece j := T13X_minusPiece i
    rw [h1, hlin Minus.T13 _ T13X_minusPiece, hlin Minus.T13 _ T13X_minusPiece, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    have e := congrArg (fun z : ℤ ↦ (z : ℂ)) (Minus.hecke_cube l i)
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at e
    rw [show (∑ j, (Minus.T13 l j : ℂ) * ∑ j_1, (Minus.T13 j j_1 : ℂ) * (Minus.T13 j_1 i : ℂ)) =
      ∑ x, (∑ j, (Minus.T13 l j : ℂ) * (Minus.T13 j x : ℂ)) * (Minus.T13 x i : ℂ) by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm]
    rw [e]
  simp only [map_sum, map_smul, hcube, smul_comm (c _) (-16 : ℂ), Finset.smul_sum]

end
end Paper60.Row48Hecke

#print axioms Paper60.Row48Hecke.T13X_plus
#print axioms Paper60.Row48Hecke.T13X_minus
#print axioms Paper60.Row48Hecke.mem_Wp_of_delta
#print axioms Paper60.Row48Hecke.mem_Wm_of_delta
