import SFScanS2X0L108VTab
import SectionEightFiveSeries

/-! # X0L108: residues `84..95` of the literal packed series (s2, generated) -/

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.S2X0L108
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Five

theorem vblock7 : ∀ i : ZMod 108, i.val / 12 = 7 → vtab i = series (2^96 : ℤ) 703 i := by
  decide +kernel

end Paper60.SFScan.S2X0L108
