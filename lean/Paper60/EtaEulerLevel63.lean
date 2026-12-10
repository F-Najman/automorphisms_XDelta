import Paper60.EtaEulerExpansion
import Paper60.Level63EtaForms

/-! The integral width-one expansions of the seven eta forms on the exceptional curve. -/

namespace Paper60.Level63

open scoped BigOperators

private theorem eta_initial_exponent :
    ∀ i : Fin 7, (∑ d ∈ (63 : ℕ).divisors, (d : ℤ) * etaExponent i d) =
      24 * (etaOrderAtInfinity i : ℤ) := by
  decide +kernel

/-- The actual analytic q-expansion of each of the seven cusp forms is obtained
by casting its integral Euler series coefficientwise. -/
theorem etaCuspForm_qExpansion_eq_etaEulerSeries (i : Fin 7) :
    UpperHalfPlane.qExpansion 1 (etaCuspForm i : UpperHalfPlane → ℂ) =
      (etaEulerSeries 63 (etaExponent i) (etaOrderAtInfinity i)).map (Int.castRingHom ℂ) := by
  rw [coe_etaCuspForm]
  exact qExpansion_etaQuotient_eq_etaEulerSeries 63 _ _ (eta_initial_exponent i)

end Paper60.Level63
