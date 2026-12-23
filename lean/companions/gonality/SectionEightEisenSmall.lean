import SectionEightEisenTrace
import SectionEightEisen17
import SectionEightEisen19
import SectionEightEisen23

/-! # First three non-scalar trace certificates at 2 -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level17
theorem lower (hv : validB 17 65538 = true) :
    (13 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact certificate (bound := 24) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (fun _ => invariant_pm hv (by decide +kernel)) q expanded
    degrees (by decide +kernel) 13872 (by decide) 1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using pivots) 9 (by decide)
    A D heckeChecked diamondChecked 13 traceChecked

#print axioms lower
end Level17

namespace Level19
theorem lower (hv : validB 19 262146 = true) :
    (18 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact certificate (bound := 30) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (fun _ => invariant_pm hv (by decide +kernel)) q expanded
    degrees (by decide +kernel) 17328 (by decide) 1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using pivots) 10 (by decide)
    A D heckeChecked diamondChecked 18 traceChecked

#print axioms lower
end Level19

namespace Level23
theorem lower (hv : validB 23 4194306 = true) :
    (31 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact certificate (bound := 44) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (fun _ => invariant_pm hv (by decide +kernel)) q expanded
    degrees (by decide +kernel) 25392 (by decide) 1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using pivots) 12 (by decide)
    A D heckeChecked diamondChecked 31 traceChecked

#print axioms lower
end Level23

end Paper60.OggPort.Scan.Eisen
