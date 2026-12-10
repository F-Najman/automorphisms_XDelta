import Paper60.Congruence
import Paper60.CompactCurve
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

/-! # Small levels: `X_Δ(N)` has genus at most one for `1 ≤ N ≤ 12`

* `genus_anti`: for finite-index `H ≤ K ≤ SL₂(ℤ)`, `g(X(K)) ≤ g(X(H))`
  (Riemann–Hurwitz for the cover `X(H) → X(K)`, TauCeti).
* `genus_Gamma_le_one`: `g(X(N)) ≤ 1` for `2 ≤ N ≤ 6` (from `12 g + 6 ε∞ = 12 + N ε∞`).
* `genus_Gamma1_*` for `N = 7, …, 12`: exact genus of `X₁(N)` from
  `24 g + 12 ε∞ = 24 + [SL₂(ℤ) : Γ₁(N)]` and `2 ε∞ = ∑_{d ∣ N} φ(d) φ(N/d)`.
* `result`: `Analytic.genus (gammaDelta N Δ) ≤ 1` for `1 ≤ N ≤ 12` and every `Δ`.
-/

namespace Paper60.IndependentWork.SmallGenus

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

/-- **Genus monotonicity.** If `H ≤ K` are finite-index subgroups of `SL₂(ℤ)`, the genus of
`X(K)` is at most that of `X(H)`. -/
theorem genus_anti {H K : Subgroup SL(2, ℤ)} [H.FiniteIndex] [K.FiniteIndex] (hle : H ≤ K) :
    Analytic.genus K ≤ Analytic.genus H := by
  have hle' : H.map sl2zToPSL2R ≤ K.map sl2zToPSL2R := Subgroup.map_mono hle
  have hH := H.relIndex_map_sl2zToPSL2R
  have hm := Subgroup.relIndex_mul_relIndex (H.map sl2zToPSL2R) (K.map sl2zToPSL2R)
    psl2zToPSL2R.range hle' K.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hHne : H.withCenter.index ≠ 0 := fun h =>
    Subgroup.FiniteIndex.index_ne_zero (H := H)
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le H.le_withCenter))
  rw [hH] at hm
  have hrel : (H.map sl2zToPSL2R).relIndex (K.map sl2zToPSL2R) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hHne hm.symm
  have : (H.map sl2zToPSL2R).IsFiniteRelIndex (K.map sl2zToPSL2R) := ⟨hrel⟩
  have heq := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    hle' K.isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus H : ℤ) - 2 =
    ((H.map sl2zToPSL2R).relIndex (K.map sl2zToPSL2R) : ℤ) * (2 * (Analytic.genus K : ℤ) - 2) +
      _ at heq
  have h1 : (1 : ℤ) ≤ ((H.map sl2zToPSL2R).relIndex (K.map sl2zToPSL2R) : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrel
  rcases Nat.eq_zero_or_pos (Analytic.genus K) with hK | hK
  · omega
  · have hK' : (0 : ℤ) ≤ 2 * (Analytic.genus K : ℤ) - 2 := by omega
    have := mul_le_mul_of_nonneg_right h1 hK'
    have hR : (0 : ℤ) ≤ (RiemannSurface.ramificationDegree
        (Subgroup.compactifiedQuotientMap hle') : ℤ) := Nat.cast_nonneg _
    nlinarith

/-- The genus formula for `X(N)`, `12 g + 6 ε∞ = 12 + N ε∞`, gives `g(X(N)) ≤ 1` for `N ≤ 6`. -/
theorem genus_Gamma_le_one (N : ℕ) [NeZero N] (h2 : 2 ≤ N) (h6 : N ≤ 6) :
    Analytic.genus (Gamma N) ≤ 1 := by
  have h := twelve_mul_genus_compactifiedQuotient_Gamma_add N h2
  change 12 * Analytic.genus (Gamma N) + 6 * _ = 12 + N * _ at h
  have : N * Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit ≤
      6 * Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit := Nat.mul_le_mul_right _ h6
  omega

/-- The genus formula `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + [SL₂(ℤ) : ±H]` at `H = SL₂(ℤ)`. -/
theorem genus_top_le_one : Analytic.genus (⊤ : Subgroup SL(2, ℤ)) ≤ 1 := by
  have h := (⊤ : Subgroup SL(2, ℤ)).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [top_le_iff.mp (⊤ : Subgroup SL(2, ℤ)).le_withCenter, Subgroup.index_top] at h
  change 12 * Analytic.genus ⊤ + _ + _ + _ = 13 at h
  omega

/-- From `24 g + 12 ε∞ = 24 + [SL₂(ℤ) : Γ₁(N)]` and `2 ε∞ = ∑_{d ∣ N} φ(d) φ(N/d)`. -/
theorem genus_Gamma1_eq (N : ℕ) [NeZero N] (h5 : 5 ≤ N) :
    24 * Analytic.genus (Gamma1 N) + 6 * ∑ d ∈ N.divisors, Nat.totient d * Nat.totient (N / d) =
      24 + N.totient * (Gamma0 N).index := by
  have h := twenty_four_mul_genus_compactifiedQuotient_Gamma1_add N (by omega)
  have hc := card_cuspOrbit_Gamma1 N (by omega) (by omega)
  rw [Gamma1_index, Nat.card_eq_fintype_card (α := (ZMod N)ˣ), ZMod.card_units_eq_totient] at h
  change 24 * Analytic.genus (Gamma1 N) + 12 * _ = _ at h
  omega

theorem gamma0_index_7 : (Gamma0 7).index = 8 := Gamma0_prime_index 7 (by norm_num)
theorem gamma0_index_8 : (Gamma0 8).index = 12 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Gamma0_prime_power_index 2 (by norm_num) 3 (by norm_num)]
  norm_num
theorem gamma0_index_9 : (Gamma0 9).index = 12 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Gamma0_prime_power_index 3 (by norm_num) 2 (by norm_num)]
  norm_num
theorem gamma0_index_10 : (Gamma0 10).index = 18 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_index 2 (by norm_num), Gamma0_prime_index 5 (by norm_num)]
theorem gamma0_index_11 : (Gamma0 11).index = 12 := Gamma0_prime_index 11 (by norm_num)
theorem gamma0_index_12 : (Gamma0 12).index = 24 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_power_index 2 (by norm_num) 2 (by norm_num), Gamma0_prime_index 3 (by norm_num)]
  norm_num

theorem genus_Gamma1_7 : Analytic.genus (Gamma1 7) = 0 := by
  have h := genus_Gamma1_eq 7 (by norm_num)
  rw [gamma0_index_7, show ∑ d ∈ Nat.divisors 7, Nat.totient d * Nat.totient (7 / d) = 12 by
    decide, show Nat.totient 7 = 6 by decide] at h
  omega

theorem genus_Gamma1_8 : Analytic.genus (Gamma1 8) = 0 := by
  have h := genus_Gamma1_eq 8 (by norm_num)
  rw [gamma0_index_8, show ∑ d ∈ Nat.divisors 8, Nat.totient d * Nat.totient (8 / d) = 12 by
    decide, show Nat.totient 8 = 4 by decide] at h
  omega

theorem genus_Gamma1_9 : Analytic.genus (Gamma1 9) = 0 := by
  have h := genus_Gamma1_eq 9 (by norm_num)
  rw [gamma0_index_9, show ∑ d ∈ Nat.divisors 9, Nat.totient d * Nat.totient (9 / d) = 16 by
    decide, show Nat.totient 9 = 6 by decide] at h
  omega

theorem genus_Gamma1_10 : Analytic.genus (Gamma1 10) = 0 := by
  have h := genus_Gamma1_eq 10 (by norm_num)
  rw [gamma0_index_10, show ∑ d ∈ Nat.divisors 10, Nat.totient d * Nat.totient (10 / d) = 16 by
    decide, show Nat.totient 10 = 4 by decide] at h
  omega

theorem genus_Gamma1_11 : Analytic.genus (Gamma1 11) = 1 := by
  have h := genus_Gamma1_eq 11 (by norm_num)
  rw [gamma0_index_11, show ∑ d ∈ Nat.divisors 11, Nat.totient d * Nat.totient (11 / d) = 20 by
    decide, show Nat.totient 11 = 10 by decide] at h
  omega

theorem genus_Gamma1_12 : Analytic.genus (Gamma1 12) = 0 := by
  have h := genus_Gamma1_eq 12 (by norm_num)
  rw [gamma0_index_12, show ∑ d ∈ Nat.divisors 12, Nat.totient d * Nat.totient (12 / d) = 20 by
    decide, show Nat.totient 12 = 4 by decide] at h
  omega

/-- `g(X₁(N)) ≤ 1` for `7 ≤ N ≤ 12`. -/
theorem genus_Gamma1_le_one (N : ℕ) [NeZero N] (h7 : 7 ≤ N) (h12 : N ≤ 12) :
    Analytic.genus (Gamma1 N) ≤ 1 := by
  interval_cases N
  · rw [genus_Gamma1_7]; decide
  · rw [genus_Gamma1_8]; decide
  · rw [genus_Gamma1_9]; decide
  · rw [genus_Gamma1_10]; decide
  · rw [genus_Gamma1_11]
  · rw [genus_Gamma1_12]; decide

/-- **Every signed intermediate curve `X_Δ(N)` with `1 ≤ N ≤ 12` has complex genus at most one.**
(`[NeZero N]` is the hypothesis `1 ≤ N`; it is needed for `Γ_Δ(N)` to have finite index.) -/
theorem result (N : ℕ) [NeZero N] (hN : N ≤ 12) (Δ : Subgroup (ZMod N)ˣ) :
    Analytic.genus (gammaDelta N Δ) ≤ 1 := by
  have h1 := NeZero.one_le (n := N)
  rcases Nat.lt_or_ge N 7 with h | h
  · rcases Nat.lt_or_ge N 2 with h' | h'
    · obtain rfl : N = 1 := by omega
      have htop : (⊤ : Subgroup SL(2, ℤ)) ≤ gammaDelta 1 Δ := fun _ _ =>
        mem_gammaDelta_entries_iff.mpr ⟨Subsingleton.elim _ _, 1, Δ.one_mem, Subsingleton.elim _ _⟩
      exact (genus_anti htop).trans genus_top_le_one
    · exact (genus_anti ((Gamma_le_Gamma1 N).trans (gamma1_le_gammaDelta N Δ))).trans
        (genus_Gamma_le_one N h' (by omega))
  · exact (genus_anti (gamma1_le_gammaDelta N Δ)).trans (genus_Gamma1_le_one N h hN)

/-- The same statement with the hypothesis `1 ≤ N` written explicitly. -/
theorem result_of_one_le (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ 12) (Δ : Subgroup (ZMod N)ˣ) :
    haveI : NeZero N := ⟨by omega⟩
    Analytic.genus (gammaDelta N Δ) ≤ 1 :=
  haveI : NeZero N := ⟨by omega⟩
  result N hN Δ

end Paper60.IndependentWork.SmallGenus

#print axioms Paper60.IndependentWork.SmallGenus.genus_anti
#print axioms Paper60.IndependentWork.SmallGenus.genus_Gamma1_11
#print axioms Paper60.IndependentWork.SmallGenus.result
#print axioms Paper60.IndependentWork.SmallGenus.result_of_one_le
