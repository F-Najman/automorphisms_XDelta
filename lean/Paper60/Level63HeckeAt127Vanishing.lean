import Paper60.Level63HeckeAt127Coefficients
import Paper60.EtaEulerLevel63

/-! Support restrictions on the eta coefficients used by the Hecke matrix. -/

namespace Paper60.Level63.HeckeAt127

open UpperHalfPlane PowerSeries
open scoped UpperHalfPlane ModularForm

private theorem eulerFactor_rescale {d : ℕ} (hd : d ≠ 0) {r : ℤ} (hr : 0 ≤ r) :
    etaEulerFactor (3 * d) r =
      expand 3 (by decide) (etaEulerFactor d r) := by
  have h3d : 3 * d ≠ 0 := Nat.mul_ne_zero (by decide) hd
  rw [etaEulerFactor, dite_eq_right h3d, ite_eq_left hr, etaEulerFactor, dite_eq_right hd, ite_eq_left hr,
    map_pow, PowerSeries.expand_mul]

private theorem eulerFactor_zero (d : ℕ) : etaEulerFactor d 0 = 1 := by
  by_cases hd : d = 0 <;> simp [etaEulerFactor, hd]

/-- The second, fourth and fifth eta forms have support in a single residue class
modulo three because their nonconstant Euler factors involve only powers of q cubed. -/
def supportedRow : Fin 3 → Fin 7 := ![1, 3, 4]

private theorem etaExponent_divisibility (i : Fin 3) {d : ℕ} (hd : d ∈ (63 : ℕ).divisors) :
    etaExponent (supportedRow i) d = 0 ∨ (3 ∣ d ∧ 0 ≤ etaExponent (supportedRow i) d) := by
  have h : ∀ (i : Fin 3) (d : Fin 64), d.val ∈ (63 : ℕ).divisors →
      etaExponent (supportedRow i) d.val = 0 ∨
        (3 ∣ d.val ∧ 0 ≤ etaExponent (supportedRow i) d.val) := by decide +kernel
  have hd' : d < 64 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hd))
  exact h i ⟨d, hd'⟩ hd

/-- An exact vanishing criterion valid in all degrees, including the Hecke samples. -/
theorem eta_coeff_zero_of_not_dvd (i : Fin 3) {n : ℕ}
    (hn : ¬ 3 ∣ n - etaOrderAtInfinity (supportedRow i)) :
    (qExpansion 1 (etaCuspForm (supportedRow i) : ℍ → ℂ)).coeff n = 0 := by
  have hP : (∏ d ∈ (63 : ℕ).divisors, etaEulerFactor d (etaExponent (supportedRow i) d)) =
      expand 3 (by decide)
        (∏ d ∈ (63 : ℕ).divisors, etaEulerFactor (d / 3) (etaExponent (supportedRow i) d)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro d hd
    obtain h | ⟨⟨d', rfl⟩, hr⟩ := etaExponent_divisibility i hd
    · rw [h, eulerFactor_zero, eulerFactor_zero, map_one]
    · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      exact eulerFactor_rescale (fun h ↦ by
        subst d'
        simp at hd) hr
  rw [etaCuspForm_qExpansion_eq_etaEulerSeries, coeff_map, etaEulerSeries, hP,
    coeff_X_pow_mul']
  split
  · rw [coeff_expand_of_not_dvd 3 (by decide) _ hn]
    simp
  · simp

/-- The entries forced to vanish by the residue class agree with the archived table. -/
theorem eta_sample_of_not_dvd (i : Fin 3) (j : Fin 9)
    (hj : ¬ 3 ∣ sampleIndex j - etaOrderAtInfinity (supportedRow i)) :
    (qExpansion 1 (etaCuspForm (supportedRow i) : ℍ → ℂ)).coeff (sampleIndex j) =
      (etaSamples (supportedRow i) j : ℂ) := by
  have h : ∀ (i : Fin 3) (j : Fin 9),
      (¬ 3 ∣ sampleIndex j - etaOrderAtInfinity (supportedRow i)) →
      etaSamples (supportedRow i) j = 0 := by decide +kernel
  rw [eta_coeff_zero_of_not_dvd i hj, h i j hj, Int.cast_zero]

/-- The Hecke characteristic polynomial requires only the samples whose vanishing
does not follow from the residue-class restriction above. -/
theorem charpoly_T_of_remaining_eta_samples (hη : ∀ (k : Fin 7) (j : Fin 9),
    (∀ i : Fin 3, k = supportedRow i → 3 ∣ sampleIndex j - etaOrderAtInfinity k) →
    (qExpansion 1 (etaCuspForm k : ℍ → ℂ)).coeff (sampleIndex j) = (etaSamples k j : ℂ)) :
    (LinearMap.toMatrix cuspBasis cuspBasis T).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X - 8) ^ 2 * (Polynomial.X + 16) ^ 4 := by
  apply charpoly_T_of_eta_samples
  intro k j
  by_cases hk : ∀ i : Fin 3, k = supportedRow i → 3 ∣ sampleIndex j - etaOrderAtInfinity k
  · exact hη k j hk
  · push Not at hk
    obtain ⟨i, rfl, hi⟩ := hk
    exact eta_sample_of_not_dvd i j hi

end Paper60.Level63.HeckeAt127
