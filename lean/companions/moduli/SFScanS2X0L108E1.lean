import SFScanS2X0L108VS

/-! # X0L108: packed check of the coefficients of form 1, `n ≤ 703` (s2; one form per module) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.S2X0L108
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Three.Packed Paper60.OggPort.Scan.Five

theorem expanded1 : ∀ n : Fin (703 + 1), jet e (w 1) n = q 1 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 1) (q 1)
    vtab (by decide) (by decide) (by decide) digits
    _ _ (by decide) vtab_pack
  all_goals decide +kernel

end Paper60.SFScan.S2X0L108
