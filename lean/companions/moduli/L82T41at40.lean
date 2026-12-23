import L82Jets40
import Paper60.Row40Hecke.Hecke7
import Paper60.Row40Hecke.Upstairs
import Paper60.Row40Hecke.MinusVanishing

/-! # T₄₁ on S₂(Γ_Δ(40)) (Worker 2)

* On the genus-five curve Y (S₂(Γ_Δ′(40)), basis `Row40.etaCuspForm`), T₄₁ is diagonal with
  eigenvalues (6, 6, −6, 2, 2) (`T41_etaCuspForm`). By the coefficient formula
  a_m(T₄₁f) = a_{41m}(f) for 41 ∤ m, it suffices to compare at the pivots 1, 2, 3, 5, 7, i.e. at the
  degrees 41, 82, 123, 205, 287 certified in `L82Jets40` (Euler products to degree 287).
* On the −1 eigenspace of δ = ⟨9⟩ in S₂(Γ_Δ(40)) (span of `Minus.minusBasis`, CM by ℚ(i)),
  T₄₁ = −8 (`T41X_minus`). The coefficients of the basis at 41·(1, 2, 4, 5) and 82·(1, 2, 4, 5)
  are −8 times those at the pivots (Gaussian-integer twisted divisor sums, by `decide`).
* `pullbackY_T41`: T₄₁ commutes with the pullback Y → X. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.T41at40

open Paper60.Row40 Paper60.Row40Hecke Paper60.Row40Hecke.Minus
open Paper60.IndependentWork.HeckeInclusion CongruenceSubgroup UpperHalfPlane TauCeti
  HeckeRing.GL2

noncomputable section

/-- T₄₁ on S₂(Γ_Δ′(40)). -/
def T41 : Module.End ℂ S40 := heckeH gamma1_le_row17 row17_le_gamma0 41

/-- T₄₁ on S₂(Γ_Δ(40)). -/
def T41X : Module.End ℂ SX := heckeH gamma1_le_row16 row16_le_gamma0 41

theorem coeff_T41 (f : S40) (m : ℕ) (hm : ¬ 41 ∣ m) :
    coeffLM m (T41 f) = coeffLM (41 * m) f := by
  rw [coeffLM_apply, coeffLM_apply]
  change (qExpansion 1 (resH gamma1_le_row17 (heckeH gamma1_le_row17 row17_le_gamma0 41 f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row17 f : ℍ → ℂ)).coeff (41 * m)
  rw [resH_heckeH]
  have hp : Nat.Prime 41 := by norm_num
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH gamma1_le_row17 f) m
  norm_num [heckeTCuspNat, hm] at he ⊢
  exact he

/-- The coefficients of the basis forms at the degrees 41·(1, 2, 3, 5, 7). -/
def atT (i k : Fin 5) : ℤ := ∑ j, etaMatrix i j * Jets40.pieceAt j k

private theorem coeffLM_piece_at (i k : Fin 5) :
    coeffLM (Jets40.targets k) (etaPiece i) = (Jets40.pieceAt i k : ℂ) := by
  rw [coeffLM_apply]
  change PowerSeries.coeff (Jets40.targets k) (qExpansion 1 (etaPiece i)) = _
  rw [qExpansion_etaPiece, PowerSeries.coeff_map, Jets40.coeff_etaSeries_at]
  rfl

theorem coeffLM_at (i k : Fin 5) : coeffLM (Jets40.targets k) (etaCuspForm i) = (atT i k : ℂ) := by
  rw [atT, etaCuspForm, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, coeffLM_piece_at, smul_eq_mul]

/-- The eigenvalues of T₄₁ on the basis of S₂(Γ_Δ′(40)). -/
def t41 : Fin 5 → ℤ := ![6, 6, -6, 2, 2]

private theorem targets_eq : ∀ k : Fin 5, Jets40.targets k = 41 * (secSample k).val := by decide

private theorem not_dvd : ∀ k : Fin 5, ¬ 41 ∣ (secSample k).val := by decide

private theorem atT_eq : ∀ j k : Fin 5, atT j k = t41 j * jet j (secSample k) := by
  decide +kernel

theorem T41_etaCuspForm (j : Fin 5) : T41 (etaCuspForm j) = (t41 j : ℂ) • etaCuspForm j := by
  apply eq_of_pivots
  intro k
  rw [coeff_T41 _ _ (not_dvd k), ← targets_eq, coeffLM_at, map_smul, smul_eq_mul,
    coeffLM_apply, coeff_etaCuspForm, atT_eq]
  push_cast
  ring

private theorem resH_pullbackY' (g : S40) :
    resH gamma1_le_row16 (pullbackY g) = resH gamma1_le_row17 g := by
  apply DFunLike.coe_injective
  rw [coe_resH, coe_resH, coe_pullbackY]

theorem pullbackY_T41 (g : S40) : pullbackY (T41 g) = T41X (pullbackY g) := by
  apply resH_injective gamma1_le_row16
  rw [resH_pullbackY', T41X, resH_heckeH, resH_pullbackY', T41, resH_heckeH]

/-! ### The −1 eigenspace -/

theorem coeffX_T41X (f : SX) (m : ℕ) (hm : ¬ 41 ∣ m) : coeffX m (T41X f) = coeffX (41 * m) f := by
  rw [T41X, coeffX_heckeH 41 (by norm_num) f m]
  simp [hm]

private theorem coeffPZ_41 : ∀ m : Fin 4,
    coeffPZ psi5Z (41 * pivotsM m) = -8 * coeffPZ psi5Z (pivotsM m) ∧
    coeffPZ psi5Z (2 * (41 * pivotsM m)) = -8 * coeffPZ psi5Z (2 * pivotsM m) ∧
    coeffPZ psi5barZ (41 * pivotsM m) = -8 * coeffPZ psi5barZ (pivotsM m) ∧
    coeffPZ psi5barZ (2 * (41 * pivotsM m)) = -8 * coeffPZ psi5barZ (2 * pivotsM m) := by
  decide +kernel

private theorem not_dvdM : ∀ m : Fin 4, ¬ 41 ∣ pivotsM m := by decide

theorem coeffX_T41X_minusBasis (j m : Fin 4) :
    coeffX (pivotsM m) (T41X (minusBasis j)) = -8 * coeffX (pivotsM m) (minusBasis j) := by
  rw [coeffX_T41X _ _ (not_dvdM m)]
  obtain ⟨h1, h2, h3, h4⟩ := coeffPZ_41 m
  fin_cases j
  · show coeffX _ P1 = -8 * coeffX _ P1
    rw [coeffX_P1, coeffX_P1, h1]; simp [map_mul, map_neg, map_ofNat]
  · show coeffX _ (U2X P1) = -8 * coeffX _ (U2X P1)
    rw [coeffX_U2X, coeffX_U2X, coeffX_P1, coeffX_P1, h2]; simp [map_mul, map_neg, map_ofNat]
  · show coeffX _ P2 = -8 * coeffX _ P2
    rw [coeffX_P2, coeffX_P2, h3]; simp [map_mul, map_neg, map_ofNat]
  · show coeffX _ (U2X P2) = -8 * coeffX _ (U2X P2)
    rw [coeffX_U2X, coeffX_U2X, coeffX_P2, coeffX_P2, h4]; simp [map_mul, map_neg, map_ofNat]

theorem T41X_minusBasis (j : Fin 4) : T41X (minusBasis j) = (-8 : ℂ) • minusBasis j := by
  have hd : delta (T41X (minusBasis j) - (-8 : ℂ) • minusBasis j) =
      -(T41X (minusBasis j) - (-8 : ℂ) • minusBasis j) := by
    rw [map_sub, map_smul, T41X, delta_heckeH_of_minus 41 (delta_minusBasis j),
      delta_minusBasis, smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
  have hmem := mem_W_of_minus hd
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have h0 := coeffs_eq_zero c fun m ↦ by
    rw [hc, map_sub, map_smul, coeffX_T41X_minusBasis, smul_eq_mul, sub_self]
  rw [h0] at hc
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hc
  exact sub_eq_zero.mp hc.symm

/-- **T₄₁ = −8 on the −1 eigenspace of δ.** -/
theorem T41X_minus (f : SX) (hf : delta f = -f) : T41X f = (-8 : ℂ) • f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_W_of_minus hf)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, T41X_minusBasis, smul_comm]

end

end Paper60.Lemma82.T41at40

#print axioms Paper60.Lemma82.T41at40.T41_etaCuspForm
#print axioms Paper60.Lemma82.T41at40.pullbackY_T41
#print axioms Paper60.Lemma82.T41at40.T41X_minus
