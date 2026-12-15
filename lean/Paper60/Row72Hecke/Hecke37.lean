import Paper60.Row72Hecke.DimensionX
import Paper60.Row72Hecke.Samples72
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # The genuine T₃₇ on the two diamond eigenspaces at level 72

`SX` is the space of weight-two cusp forms on Γ_Δ(72) (Table 1, zero-based row 34), `delta` = ⟨37⟩
and `T37X` is Tau Ceti's T₃₇ restricted to it.

* aₙ(T₃₇f) = a₃₇ₙ(f) + 37·[37 ∣ n]·a_{n/37}(⟨37⟩f), and ⟨37⟩ = δ.
* The nine plus and sixteen minus eta quotients are independent on their sample coefficients.
  Since dim S₂(Γ_Δ(72)) ≤ 25 (`DimX.finrank_SX_le`), they span the δ = 1 and δ = −1 eigenspaces.
* T₃₇ commutes with δ. Its matrices on the two bases are those of `Samples72`, compared on the
  sample coefficients, which only involve coefficients up to 740.

`T37X_plus`: (T₃₇ − 6)(T₃₇ + 10)(T₃₇ − 2) = 0 on δ = 1. `T37X_minus`: T₃₇(T₃₇² + 64) = 0 on
δ = −1. -/

namespace Paper60.Row72Hecke

open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries
open scoped MatrixGroups

noncomputable section

attribute [local instance] DimX.finiteDimensional_SX

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(72)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 72) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_row34)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- T₃₇ on S₂(Γ_Δ(72)). -/
def T37X : Module.End ℂ SX := heckeH gamma1_le_row34 row34_le_gamma0 37

theorem coeffX_heckeH (p : ℕ) [NeZero p] (hp : p.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_row34 row34_le_gamma0 p f) = coeffX (p * m) f +
      if p ∣ m then (p : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 p (resH gamma1_le_row34 f) : ℍ → ℂ)).coeff (m / p) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_row34 (heckeH gamma1_le_row34 row34_le_gamma0 p f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row34 f : ℍ → ℂ)).coeff (p * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH gamma1_le_row34 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- ⟨37⟩ on S₂(Γ_Δ(72)) is δ. -/
theorem diamond_thirtyseven (f : SX) :
    diamondOpCuspNat 2 37 (resH gamma1_le_row34 f) = resH gamma1_le_row34 (delta f) := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 37 72), delta, resH_diamondH]
  rfl

theorem coeffX_T37X (f : SX) (m : ℕ) :
    coeffX m (T37X f) = coeffX (37 * m) f +
      if 37 ∣ m then 37 * coeffX (m / 37) (delta f) else 0 := by
  rw [T37X, coeffX_heckeH 37 (by norm_num), diamond_thirtyseven]
  rfl

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(72)). -/
theorem diamondH_heckeH (d : (ZMod 72)ˣ) (p : ℕ) [NeZero p] (f : SX) :
    diamondH gamma1_le_row34 row34_le_gamma0 d (heckeH gamma1_le_row34 row34_le_gamma0 p f) =
      heckeH gamma1_le_row34 row34_le_gamma0 p (diamondH gamma1_le_row34 row34_le_gamma0 d f) := by
  apply resH_injective gamma1_le_row34
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 p d).eq _).symm

theorem delta_T37X (f : SX) : delta (T37X f) = T37X (delta f) := diamondH_heckeH d37 37 f

/-! ### Coefficients of the eta quotients -/

theorem coeffX_plusPiece (i : Fin 9) (n : Fin 741) :
    coeffX n (plusPiece i) = (Plus.jet i n : ℂ) := by
  rw [coeffX_apply]
  rw [qExpansion_plusPiece, PowerSeries.coeff_map, plusJet_coeff i n]
  rfl

theorem coeffX_minusPiece (i : Fin 16) (n : Fin 741) :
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

/-- The span of the nine plus forms. -/
abbrev Wp : Submodule ℂ SX := Submodule.span ℂ (Set.range plusPiece)

/-- The span of the sixteen minus forms. -/
abbrev Wm : Submodule ℂ SX := Submodule.span ℂ (Set.range minusPiece)

private theorem plus_coeffs_zero (c : Fin 9 → ℂ)
    (h : ∀ k, coeffX (Plus.sample k) (∑ i, c i • plusPiece i) = 0) : c = 0 := by
  refine coeffs_zero_of_samples (fun i k => (Plus.jet i (Plus.sample k) : ℂ))
    (fun k j => (Plus.sampleInv k j : ℂ)) 12 (by norm_num) (fun i j => ?_) c (fun k => ?_)
  · have e := congrArg (Int.cast : ℤ → ℂ) (Plus.independent_samples i j)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  · have e := h k
    simpa only [map_sum, map_smul, smul_eq_mul, coeffX_plusPiece] using e

private theorem minus_coeffs_zero (c : Fin 16 → ℂ)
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
  have h25 := DimX.finrank_SX_le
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

/-- **The δ = −1 eigenspace is spanned by the sixteen minus eta quotients.** -/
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

/-! ### T₃₇ on the two bases -/

private theorem coeffX_T37X_sample (b : SX) (jet : Fin 741 → ℤ) (sign : ℤ)
    (hb : ∀ n : Fin 741, coeffX n b = (jet n : ℂ)) (hd : delta b = (sign : ℂ) • b)
    (n : ℕ) (hn : 37 * n < 741) :
    coeffX n (T37X b) =
      ((jet ⟨37 * n, hn⟩ + if 37 ∣ n then sign * 37 * jet (Fin.ofNat 741 (n / 37)) else 0 : ℤ) :
        ℂ) := by
  have h1 : coeffX (37 * n) b = (jet ⟨37 * n, hn⟩ : ℂ) := hb ⟨37 * n, hn⟩
  rw [coeffX_T37X, h1, hd]
  split_ifs with h37
  · have h2 : coeffX (n / 37) b = (jet (Fin.ofNat 741 (n / 37)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [map_smul, smul_eq_mul, h2]
    push_cast
    ring
  · simp

theorem T37X_plusPiece (i : Fin 9) :
    T37X (plusPiece i) = ∑ j, (Plus.T37 j i : ℂ) • plusPiece j := by
  have hmem1 : T37X (plusPiece i) ∈ Wp :=
    mem_Wp_of_delta (by rw [delta_T37X, delta_plusPiece, one_smul])
  have hmem2 : ∑ j, (Plus.T37 j i : ℂ) • plusPiece j ∈ Wp :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_plus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T37X_sample _ (Plus.jet i) 1 (coeffX_plusPiece i)
    (by rw [delta_plusPiece, Int.cast_one]) _ (Plus.sample_bound k), map_sum]
  have e := congrArg (Int.cast : ℤ → ℂ) (Plus.hecke_samples i k)
  simp only [Plus.atThirtySeven, Plus.sample_bound k, ↓reduceDIte] at e
  rw [one_mul, ← e]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, coeffX_plusPiece]

theorem T37X_minusPiece (i : Fin 16) :
    T37X (minusPiece i) = ∑ j, (Minus.T37 j i : ℂ) • minusPiece j := by
  have hmem1 : T37X (minusPiece i) ∈ Wm :=
    mem_Wm_of_delta (by rw [delta_T37X, delta_minusPiece, neg_one_smul, map_neg])
  have hmem2 : ∑ j, (Minus.T37 j i : ℂ) • minusPiece j ∈ Wm :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← sub_eq_zero]
  apply eq_zero_of_minus_samples (Submodule.sub_mem _ hmem1 hmem2)
  intro k
  rw [map_sub, sub_eq_zero, coeffX_T37X_sample _ (Minus.jet i) (-1) (coeffX_minusPiece i)
    (by rw [delta_minusPiece]; push_cast; rfl) _ (Minus.sample_bound k), map_sum]
  have e := congrArg (Int.cast : ℤ → ℂ) (Minus.hecke_samples i k)
  simp only [Minus.atThirtySeven, Minus.sample_bound k, ↓reduceDIte] at e
  rw [show ((-1 : ℤ) * 37) = -37 by norm_num, ← e]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, coeffX_minusPiece]

/-! ### From matrices to operators -/

section Basis

open Matrix Polynomial

variable {n : ℕ} (T : Module.End ℂ SX) (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → SX)

/-- Linear combinations of a family. -/
def comb : (Fin n → ℂ) →ₗ[ℂ] SX where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

variable (hT : ∀ i, T (v i) = ∑ j, (M j i : ℂ) • v j)
include hT

private theorem apply_comb (c : Fin n → ℂ) :
    T (comb v c) = comb v ((M.map (Int.cast : ℤ → ℂ)) *ᵥ c) := by
  change T (∑ i, c i • v i) = ∑ l, ((M.map (Int.cast : ℤ → ℂ)) *ᵥ c) l • v l
  simp only [map_sum, map_smul, hT, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

private theorem pow_comb (k : ℕ) (c : Fin n → ℂ) :
    (T ^ k) (comb v c) = comb v (((M.map (Int.cast : ℤ → ℂ)) ^ k) *ᵥ c) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, apply_comb T M v hT, Matrix.mulVec_mulVec, pow_succ']

/-- A cubic relation for M gives the same relation for T on the span of the family. -/
theorem cubic_of_matrix (a₂ a₁ a₀ : ℤ)
    (hM : M ^ 3 + a₂ • M ^ 2 + a₁ • M + a₀ • (1 : Matrix (Fin n) (Fin n) ℤ) = 0)
    (c : Fin n → ℂ) :
    (T ^ 3 + (a₂ : Module.End ℂ SX) * T ^ 2 + (a₁ : Module.End ℂ SX) * T +
      (a₀ : Module.End ℂ SX)) (comb v c) = 0 := by
  have hMc := congrArg (RingHom.mapMatrix (Int.castRingHom ℂ)) hM
  simp only [map_add, map_pow, map_zsmul, map_one, map_zero] at hMc
  change (M.map (Int.cast : ℤ → ℂ)) ^ 3 + a₂ • (M.map (Int.cast : ℤ → ℂ)) ^ 2 +
    a₁ • M.map (Int.cast : ℤ → ℂ) + a₀ • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 at hMc
  have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ comb v (A *ᵥ c)) hMc
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    map_add, map_zsmul, map_zero] at e
  simp only [LinearMap.add_apply, mul_apply_eq_comp, intCast_apply_eq_smul]
  rw [pow_comb T M v hT 3, pow_comb T M v hT 2, ← pow_one T, pow_comb T M v hT 1, pow_one]
  simpa only [map_zsmul, pow_one] using e

end Basis

private theorem mem_comb {n : ℕ} (v : Fin n → SX) {f : SX}
    (hf : f ∈ Submodule.span ℂ (Set.range v)) : ∃ c, f = comb v c := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  exact ⟨c, rfl⟩

/-- **(T₃₇ − 6)(T₃₇ + 10)(T₃₇ − 2) = 0 on the δ = 1 eigenspace of S₂(Γ_Δ(72)).** -/
theorem T37X_plus : ∀ f : SX, delta f = f →
    ((T37X - 6) * (T37X + 10) * (T37X - 2) : Module.End ℂ SX) f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := mem_comb plusPiece (mem_Wp_of_delta hf)
  have h := cubic_of_matrix T37X Plus.T37 plusPiece T37X_plusPiece 2 (-68) 120 Plus.hecke_cubic c
  have he : ((T37X - 6) * (T37X + 10) * (T37X - 2) : Module.End ℂ SX) =
      T37X ^ 3 + ((2 : ℤ) : Module.End ℂ SX) * T37X ^ 2 + ((-68 : ℤ) : Module.End ℂ SX) * T37X +
        ((120 : ℤ) : Module.End ℂ SX) := by
    have key := congrArg (Polynomial.aeval T37X)
      (show ((Polynomial.X - 6) * (Polynomial.X + 10) * (Polynomial.X - 2) : Polynomial ℂ) =
        Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + (-68) * Polynomial.X + 120 by ring)
    simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_ofNat, map_neg] at key
    rw [key]
    push_cast
    rfl
  rw [he]
  exact h

/-- **T₃₇(T₃₇² + 64) = 0 on the δ = −1 eigenspace of S₂(Γ_Δ(72)).** -/
theorem T37X_minus : ∀ f : SX, delta f = -f →
    (T37X * (T37X ^ 2 + 64) : Module.End ℂ SX) f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := mem_comb minusPiece (mem_Wm_of_delta hf)
  have h := cubic_of_matrix T37X Minus.T37 minusPiece T37X_minusPiece 0 64 0 Minus.hecke_cube c
  have he : (T37X * (T37X ^ 2 + 64) : Module.End ℂ SX) =
      T37X ^ 3 + ((0 : ℤ) : Module.End ℂ SX) * T37X ^ 2 + ((64 : ℤ) : Module.End ℂ SX) * T37X +
        ((0 : ℤ) : Module.End ℂ SX) := by
    have key := congrArg (Polynomial.aeval T37X)
      (show (Polynomial.X * (Polynomial.X ^ 2 + 64) : Polynomial ℂ) =
        Polynomial.X ^ 3 + 0 * Polynomial.X ^ 2 + 64 * Polynomial.X + 0 by ring)
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_ofNat, map_zero] at key
    rw [key]
    push_cast
    rfl
  rw [he]
  exact h

end
end Paper60.Row72Hecke

#print axioms Paper60.Row72Hecke.T37X_plus
#print axioms Paper60.Row72Hecke.T37X_minus
