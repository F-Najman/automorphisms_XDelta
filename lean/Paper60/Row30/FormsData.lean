import Paper60.EtaEulerExpansion

/-! # The level 30 eta expressions for Table 1, row 8

The first three eta quotients are cuspidal. The last two pairs have a common
order-zero denominator in each pair and we take the two differences.
-/

namespace Paper60.Row30

/-- Exponents of the seven eta quotients, indexed by divisor of 30. -/
def etaExponent (i : Fin 7) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![3, 1, -1, 5, -1, 1, -2] i
  | 2 => ![-1, 1, 3, -2, 1, -1, 5] i
  | 3 => ![-1, 0, 1, -1, 1, 0, 1] i
  | 5 => ![-1, 0, 1, 1, 7, -3, 0] i
  | 6 => ![1, 0, -1, 1, 0, 1, -1] i
  | 10 => ![1, 0, -1, 0, -3, 7, 1] i
  | 15 => ![3, 1, -1, -1, -3, 2, 1] i
  | 30 => ![-1, 1, 3, 1, 2, -3, -1] i
  | _ => 0

def etaOrderAtInfinity (i : Fin 7) : ℕ := ![1, 2, 3, 1, 1, 0, 0] i

theorem eta_order_infinity :
    ∀ i : Fin 7, ∑ d ∈ (30 : ℕ).divisors, (d : ℤ) * etaExponent i d =
      24 * (etaOrderAtInfinity i : ℤ) := by
  decide +kernel

/-- Width-one integral series for each eta quotient. -/
noncomputable def etaSeries (i : Fin 7) : PowerSeries ℤ :=
  etaEulerSeries 30 (etaExponent i) (etaOrderAtInfinity i)

/-- The five integral series before the echelon change of basis. -/
noncomputable def formSeries (i : Fin 5) : PowerSeries ℤ :=
  ![etaSeries 0, etaSeries 1, etaSeries 2, etaSeries 3 - etaSeries 4, etaSeries 5 - etaSeries 6] i

end Paper60.Row30
