import SFScanS2X0L108VTab
import SectionEightFiveSeries

/-! # X0L108: residues `96..107` of the literal packed series (s2, generated) -/

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.S2X0L108
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Five

theorem vblock8 : ∀ i : ZMod 108, i.val / 12 = 8 → vtab i = series (2^96 : ℤ) 703 i := by
  decide +kernel

end Paper60.SFScan.S2X0L108
