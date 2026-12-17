import SectionEightEisenTrace
import SectionEightEisenPeriods
import SectionEightEisen25
import SectionEightEisen27

/-! # Non-scalar trace certificates at 2 for levels 25 and 27 -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level25
theorem lower (hv : validB 25 16777218 = true) :
    (28 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  let : Nontrivial (ZMod 25) := ⟨⟨0, 1, by decide⟩⟩
  exact certificate (bound := 50) hv (by decide) (by decide +kernel)
    e w (fun i => UnitRow.quad_cusp UnitRow.periods25 (boundary i))
    (fun _ => invariant_pm hv (by decide +kernel)) q expanded
    degrees (by decide +kernel) 110000 (by decide) 1 (by
      simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] using pivots) 13 (by decide)
    A D heckeChecked diamondChecked 28 traceChecked

#print axioms lower
end Level25

namespace Level27
theorem lower (hv : validB 27 67108866 = true) :
    (30 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  let : Nontrivial (ZMod 27) := ⟨⟨0, 1, by decide⟩⟩
  exact certificate (bound := 54) hv (by decide) (by decide +kernel)
    e w (fun i => UnitRow.quad_cusp UnitRow.periods27 (boundary i))
    (fun _ => invariant_pm hv (by decide +kernel)) q expanded
    degrees (by decide +kernel) 2916 (by decide) 1 (by
      simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] using pivots) 14 (by decide)
    A D heckeChecked diamondChecked 30 traceChecked

#print axioms lower
end Level27

end Paper60.OggPort.Scan.Eisen
