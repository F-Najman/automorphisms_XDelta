import SectionEightTracesToOrders
import SectionEightCompleteTraces

/-! # The classification reduced to the outstanding orders

Build this file against the joint companion with the real Section 8
order lists. The focused coefficient replay omits these lists.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open Scan

theorem theorem11_iff_orders_after_traces (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ ExclusionOn remainingOrders ι :=
  theorem11_iff_orders_of_traces ι all_residual_traces difference_pair_modular

theorem analyticTheorem11_of_empty_orders (h : remainingOrders = []) : AnalyticTheorem11 := by
  apply (theorem11_iff_orders_after_traces IsAlgClosed.lift).mpr
  intro n m s _ hm
  simp [h] at hm

#print axioms theorem11_iff_orders_after_traces
#print axioms analyticTheorem11_of_empty_orders
end Paper60.OggPort
