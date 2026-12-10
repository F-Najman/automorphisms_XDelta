import Paper60.FullScanTargets
import Paper60.FullScanWork.Verdict69
import Paper60.FullScanWork.Data69.ClassSmall

/-! # Prefix of Proposition 6.9: all levels `201 ≤ n ≤ 500`

Every level is decided by `verdict` in the kernel: a re-checked factorization, verified class
numbers, an exhaustive refutation of all even local selections (with the signed unit
correction), and for the 28 published levels an explicit even selection plus crude real
membership in the candidate set. -/

namespace Paper60.FullScanWork.Prefix69

open Paper60.FullScanSpec Paper60.FullScanWork.Verdict69 Paper60.FullScanWork.ClassTab69

set_option maxRecDepth 100000 in
theorem tab_ok : tabOK Data69.classSmall = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem range_ok : (List.range' 201 300).all (fun n => verdict n Data69.classSmall) = true := by
  decide +kernel

theorem result : Paper60.FullScanSpec.Goal.Prefix69 := fun n h1 h2 =>
  range_sound (a := 201) (k := 300) le_rfl tab_ok range_ok n (by omega) (by omega)

end Paper60.FullScanWork.Prefix69
