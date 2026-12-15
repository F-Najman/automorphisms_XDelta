import Paper60.Row96Hecke.DimensionX
import Paper60.Row96Hecke.FormsEuler
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # The genuine T₅ on the two diamond eigenspaces at level 96

`SX` is the space of weight-two cusp forms on Γ_Δ(96) (Table 1, zero-based row 37), `delta` = ⟨7⟩
and `T5X` is Tau Ceti's T₅ restricted to it.

* ⟨5⟩ is the identity on S₂(Γ_Δ(96)) because 5 ∈ Δ. Hence aₙ(T₅f) = a₅ₙ(f) + 5·[5 ∣ n]·a_{n/5}(f).
* The nine plus and eight minus eta quotients are independent on their sample coefficients. Since
  dim S₂(Γ_Δ(96)) ≤ 17 (`DimX.finrank_SX_le`), they span the δ = 1 and δ = −1 eigenspaces.
* T₅ commutes with δ. Its matrices on the two bases are those of `Samples96`, compared on the sample
  coefficients, which only involve coefficients up to 55.

`T5X_plus`: T₅² = 4 on δ = 1. `T5X_minus`: T₅ = 0 on δ = −1. -/

namespace Paper60.Row96Hecke

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] DimX.finiteDimensional_SX

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(96)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 96) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_row37)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- T₅ on S₂(Γ_Δ(96)). -/
def T5X : Module.End ℂ SX := heckeH gamma1_le_row37 row37_le_gamma0 5

theorem coeffX_heckeH (p : ℕ) [NeZero p] (hp : p.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_row37 row37_le_gamma0 p f) = coeffX (p * m) f +
      if p ∣ m then (p : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 p (resH gamma1_le_row37 f) : ℍ → ℂ)).coeff (m / p) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_row37 (heckeH gamma1_le_row37 row37_le_gamma0 p f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row37 f : ℍ → ℂ)).coeff (p * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH gamma1_le_row37 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- ⟨5⟩ is the identity on S₂(Γ_Δ(96)), since 5 ∈ Δ. -/
theorem diamond_five (f : SX) :
    diamondOpCuspNat 2 5 (resH gamma1_le_row37 f) = resH gamma1_le_row37 f := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 5 96)]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective
    (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 96))
  have hmemD : (Gamma0Map 96).toHomUnits b ∈ Da := by
    rw [hb]
    exact seven_not_mem_Da_five_mem_Da.2
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 96 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row37 row37_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rwa [hb] at h

theorem coeffX_T5X (f : SX) (m : ℕ) :
    coeffX m (T5X f) = coeffX (5 * m) f + if 5 ∣ m then 5 * coeffX (m / 5) f else 0 := by
  rw [T5X, coeffX_heckeH 5 (by norm_num), diamond_five]
  rfl

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(96)). -/
theorem diamondH_heckeH (d : (ZMod 96)ˣ) (p : ℕ) [NeZero p] (f : SX) :
    diamondH gamma1_le_row37 row37_le_gamma0 d (heckeH gamma1_le_row37 row37_le_gamma0 p f) =
      heckeH gamma1_le_row37 row37_le_gamma0 p (diamondH gamma1_le_row37 row37_le_gamma0 d f) := by
  apply resH_injective gamma1_le_row37
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 p d).eq _).symm

theorem delta_T5X (f : SX) : delta (T5X f) = T5X (delta f) := diamondH_heckeH d7 5 f

/-! ### Coefficients of the eta quotients -/

theorem coeffX_plusPiece (i : Fin 9) (n : Fin 56) : coeffX n (plusPiece i) = (Plus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_plusPiece, PowerSeries.coeff_map, plusJet_coeff i n, plusJet_eq]
  rfl

theorem coeffX_minusPiece (i : Fin 8) (n : Fin 56) :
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

/-- The span of the nine plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the eight minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 9 → ℂ)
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
    (fun k j => (Minus.sampleInv k j : ℂ)) 12 (by norm_num) (fun i j => ?_) c (fun k => ?_)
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
  have h17 := DimX.finrank_SX_le
  omega

/-- **The δ = 1 eigenspace is spanned by the nine plus eta quotients.** -/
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

/-! ### T₅ on the two bases -/

private theorem coeffX_T5X_sample (b : SX) (jet : Fin 56 → ℤ)
    (hb : ∀ n : Fin 56, coeffX n b = (jet n : ℂ)) (n : ℕ) (hn : 5 * n < 56) :
    coeffX n (T5X b) =
      ((jet ⟨5 * n, hn⟩ + if 5 ∣ n then 5 * jet (Fin.ofNat 56 (n / 5)) else 0 : ℤ) : ℂ) := by
  have h1 : coeffX (5 * n) b = (jet ⟨5 * n, hn⟩ : ℂ) := hb ⟨5 * n, hn⟩
  rw [coeffX_T5X, h1]
  split_ifs with h5
  · have h2 : coeffX (n / 5) b = (jet (Fin.ofNat 56 (n / 5)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    push_cast
    ring
  · simp

theorem T5X_plusPiece (i : Fin 9) : T5X (plusPiece i) = ∑ j, (Plus.T5 j i : ℂ) • plusPiece j := by
  have hmem1 : T5X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T5X, delta_plusPiece, one_smul])
  have hmem2 : ∑ j, (Plus.T5 j i : ℂ) • plusPiece j ∈ Wp :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T5X_sample _ (Plus.jet i) (coeffX_plusPiece i) _
    (Plus.sample_bound k), map_sum]
  have e := congrArg (Int.cast : ℤ → ℂ) (Plus.hecke_samples i k)
  simp only [Plus.atFive, Plus.sample_bound k, ↓reduceDIte] at e
  rw [← e]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, coeffX_plusPiece]

theorem T5X_minusPiece (i : Fin 8) : T5X (minusPiece i) = 0 := by
  have hmem : T5X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T5X, delta_minusPiece, neg_one_smul, map_neg])
  apply eq_zero_of_minus_samples hmem
  intro k
  rw [coeffX_T5X_sample _ (Minus.jet i) (coeffX_minusPiece i) _ (Minus.sample_bound k)]
  have e := congrArg (Int.cast : ℤ → ℂ) (Minus.hecke_samples i k)
  simp only [Minus.atFive, Minus.sample_bound k, ↓reduceDIte] at e
  rw [← e, Minus.hecke_zero]
  simp

/-- **T₅² = 4 on the δ = 1 eigenspace of S₂(Γ_Δ(96)).** -/
theorem T5X_plus : ∀ f : SX, delta f = f → T5X (T5X f) = (4 : ℂ) • f := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_delta hf)
  have hsq (i : Fin 9) : T5X (T5X (plusPiece i)) = (4 : ℂ) • plusPiece i := by
    rw [T5X_plusPiece, map_sum]
    simp_rw [map_smul, T5X_plusPiece, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hm := Plus.hecke_square
    have hent (l : Fin 9) : ∑ j, (Plus.T5 j i : ℂ) * (Plus.T5 l j : ℂ) =
        if l = i then 4 else 0 := by
      have e := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℤ => ((M l i : ℤ) : ℂ)) hm
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
      push_cast at e
      rw [show (∑ j, (Plus.T5 j i : ℂ) * (Plus.T5 l j : ℂ)) =
        ∑ j, (Plus.T5 l j : ℂ) * (Plus.T5 j i : ℂ) from
          Finset.sum_congr rfl fun j _ => mul_comm _ _, e]
      split_ifs <;> simp
    simp_rw [← Finset.sum_smul, hent, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp only [map_sum, map_smul, hsq, smul_comm (4 : ℂ), Finset.smul_sum]

/-- **T₅ = 0 on the δ = −1 eigenspace of S₂(Γ_Δ(96)).** -/
theorem T5X_minus : ∀ f : SX, delta f = -f → T5X f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_delta hf)
  simp only [map_sum, map_smul, T5X_minusPiece, smul_zero, Finset.sum_const_zero]

end
end Paper60.Row96Hecke
