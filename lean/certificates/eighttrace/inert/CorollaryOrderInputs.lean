import CorollariesAfterTraces

/-! # The classification used by the corollaries

The shared lists in `CheckSectionEightOrdinary` and `CheckTableOneGeometric`
register all 37 ordinary and 42 Table 1 orders, so `Scan.remainingOrders`
is empty (`Scan.remainingOrders_eq_nil`). The classification is then
`analyticTheorem11_of_empty_orders`.
-/

set_option autoImplicit false

namespace Paper60.OggPort.Corollaries

/-- Theorem 1.1: the shared registrations leave no outstanding order. -/
theorem classification : AnalyticTheorem11 :=
  analyticTheorem11_of_empty_orders Scan.remainingOrders_eq_nil

theorem arithmetic (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    FourierClassification ι ∧ FourierCounts ι 63 delta63 9 96 48 48 :=
  (fourierTheorem11_iff ι).mpr classification

#print axioms classification
#print axioms arithmetic
end Paper60.OggPort.Corollaries
