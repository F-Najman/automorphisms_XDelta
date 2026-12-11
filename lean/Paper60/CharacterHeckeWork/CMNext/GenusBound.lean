import Paper60.CharacterHeckeWork.CMNext.Result
import Paper60.FullScanWork.Genus69

/-! The CM cusp-space inequalities at the squarefree residual levels. -/

namespace Paper60.CharacterHeckeWork.CMNext

open CongruenceSubgroup Paper60.CMBridgeWork.DimensionBridge

/-- At squarefree level the trivial-character CM inequality follows from the positive
genus threshold for `X₀(N)`. -/
theorem cm_inequality_of_squarefree (N : ℕ) [NeZero N] (hN : Squarefree N)
    (hgenus : 0 < FullScanSpec.threshold12 N) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) := by
  have h := FullScanWork.Genus69.twelve_genus N
  rw [finrank_cmSubspace_eq_zero_of_squarefree N hN]
  omega

theorem cm_inequality_510 :
    2 * Module.finrank ℂ (cmSubspace 510 1) + 1 < Analytic.genus (Gamma0 510) :=
  cm_inequality_of_squarefree 510 (by decide +kernel) (by decide +kernel)

theorem cm_inequality_570 :
    2 * Module.finrank ℂ (cmSubspace 570 1) + 1 < Analytic.genus (Gamma0 570) :=
  cm_inequality_of_squarefree 570 (by decide +kernel) (by decide +kernel)

end Paper60.CharacterHeckeWork.CMNext
