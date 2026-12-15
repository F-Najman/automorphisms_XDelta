import Paper60.Table1Row22.DimensionX
import Paper60.Table1Row22.Samples
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # T_7 on the two diamond eigenspaces, Table 1 row 22

`SX` is the space of weight-two cusp forms on Γ_Δ(48), Δ = ⟨−1, 25, 17, 31⟩ = ker (2/·),
`delta` = ⟨13⟩, and `T7X` is Tau Ceti's T_7 restricted to it. Since 7 ∈ Δ, ⟨7⟩ is trivial
on SX and aₙ(T_7f) = a_7ₙ(f) + 7·[7 ∣ n]·a_{n/7}(f).

The three plus and four minus eta quotients are independent on their sample coefficients; since
dim S₂(Γ_Δ(48)) ≤ 7 (`DimX.finrank_SX_le`) they span the δ = 1 and δ = −1 eigenspaces. Comparing
sample coefficients (up to q^84) with `Samples` gives

* `T7X_plus`: T_7 = 0 on δ = 1;
* `T7X_minus`: T_7 = -2 on δ = −1. -/

namespace Paper60.Table1Row22

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] DimX.finiteDimensional_SX

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(48)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 48) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_row22)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- T_7 on S₂(Γ_Δ(48)). -/
def T7X : Module.End ℂ SX := heckeH gamma1_le_row22 row22_le_gamma0 7

theorem coeffX_heckeH (q : ℕ) [NeZero q] (hq : q.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_row22 row22_le_gamma0 q f) = coeffX (q * m) f +
      if q ∣ m then (q : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 q (resH gamma1_le_row22 f) : ℍ → ℂ)).coeff (m / q) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_row22 (heckeH gamma1_le_row22 row22_le_gamma0 q f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row22 f : ℍ → ℂ)).coeff (q * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hq
    (resH gamma1_le_row22 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- ⟨7⟩ is trivial on S₂(Γ_Δ(48)), since 7 ∈ Δ. -/
theorem diamond_p (f : SX) :
    diamondOpCuspNat 2 7 (resH gamma1_le_row22 f) = resH gamma1_le_row22 f := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 7 48)]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 48)
    (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 48))
  have hmemD : (Gamma0Map 48).toHomUnits b ∈ Da := by
    rw [hb]
    exact L48.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 48 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row22 row22_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

theorem coeffX_T7X (f : SX) (m : ℕ) :
    coeffX m (T7X f) = coeffX (7 * m) f +
      if 7 ∣ m then 7 * coeffX (m / 7) f else 0 := by
  rw [T7X, coeffX_heckeH 7 (by norm_num), diamond_p]
  rfl

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(48)). -/
theorem diamondH_heckeH (e : (ZMod 48)ˣ) (q : ℕ) [NeZero q] (f : SX) :
    diamondH gamma1_le_row22 row22_le_gamma0 e (heckeH gamma1_le_row22 row22_le_gamma0 q f) =
      heckeH gamma1_le_row22 row22_le_gamma0 q (diamondH gamma1_le_row22 row22_le_gamma0 e f) := by
  apply resH_injective gamma1_le_row22
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 q e).eq _).symm

theorem delta_T7X (f : SX) : delta (T7X f) = T7X (delta f) := diamondH_heckeH d13 7 f

/-! ### Coefficients of the eta quotients -/

theorem coeffX_plusPiece (i : Fin 3) (n : Fin 85) :
    coeffX n (plusPiece i) = (Plus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_plusPiece, PowerSeries.coeff_map, plusJet_coeff i n]
  rfl

theorem coeffX_minusPiece (i : Fin 4) (n : Fin 85) :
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

/-- The span of the three plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the four minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 3 → ℂ)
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
    (fun k j => (Minus.sampleInv k j : ℂ)) 2 (by norm_num) (fun i j => ?_) c (fun k => ?_)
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

/-- **The δ = 1 eigenspace is spanned by the three plus eta quotients.** -/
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

/-! ### T_7 on the two bases -/

private theorem coeffX_T7X_sample (b : SX) (jet : Fin 85 → ℤ)
    (hb : ∀ n : Fin 85, coeffX n b = (jet n : ℂ)) (n : ℕ) (hn : 7 * n < 85) :
    coeffX n (T7X b) =
      ((jet ⟨7 * n, hn⟩ + if 7 ∣ n then 7 * jet (Fin.ofNat 85 (n / 7)) else 0 : ℤ) : ℂ) := by
  have h1 : coeffX (7 * n) b = (jet ⟨7 * n, hn⟩ : ℂ) := hb ⟨7 * n, hn⟩
  rw [coeffX_T7X, h1]
  split_ifs with hp
  · have h2 : coeffX (n / 7) b = (jet (Fin.ofNat 85 (n / 7)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    push_cast
    ring
  · simp

theorem T7X_plusPiece (i : Fin 3) : T7X (plusPiece i) = (0 : ℂ) • plusPiece i := by
  have hmem1 : T7X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T7X, delta_plusPiece, one_smul])
  have hmem2 : (0 : ℂ) • plusPiece i ∈ Wp :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T7X_sample _ (Plus.jet i) (coeffX_plusPiece i) _
    (Plus.sample_bound k), map_smul, smul_eq_mul, coeffX_plusPiece]
  have e := Plus.hecke_samples i k
  simp only [Plus.atP, Plus.sample_bound k, ↓reduceDIte] at e
  exact_mod_cast e.symm

theorem T7X_minusPiece (i : Fin 4) : T7X (minusPiece i) = (-2 : ℂ) • minusPiece i := by
  have hmem1 : T7X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T7X, delta_minusPiece, neg_one_smul, map_neg])
  have hmem2 : (-2 : ℂ) • minusPiece i ∈ Wm :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_minus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T7X_sample _ (Minus.jet i) (coeffX_minusPiece i) _
    (Minus.sample_bound k), map_smul, smul_eq_mul, coeffX_minusPiece]
  have e := Minus.hecke_samples i k
  simp only [Minus.atP, Minus.sample_bound k, ↓reduceDIte] at e
  exact_mod_cast e.symm

/-- **T_7 = 0 on the δ = 1 eigenspace of S₂(Γ_Δ(48)).** -/
theorem T7X_plus : ∀ f : SX, delta f = f → T7X f = (0 : ℂ) • f := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_delta hf)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, T7X_plusPiece, smul_comm]

/-- **T_7 = -2 on the δ = −1 eigenspace of S₂(Γ_Δ(48)).** -/
theorem T7X_minus : ∀ f : SX, delta f = -f → T7X f = (-2 : ℂ) • f := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_delta hf)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, T7X_minusPiece, smul_comm]

end
end Paper60.Table1Row22

#print axioms Paper60.Table1Row22.T7X_plus
#print axioms Paper60.Table1Row22.T7X_minus
