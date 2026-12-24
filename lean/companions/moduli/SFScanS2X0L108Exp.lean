import SFScanS2X0L108E0
import SFScanS2X0L108E1
import SFScanS2X0L108E2
import SFScanS2X0L108E3
import SFScanS2X0L108E4
import SFScanS2X0L108E5
import SFScanS2X0L108E6
import SFScanS2X0L108E7
import SFScanS2X0L108E8
import SFScanS2X0L108E9

/-! # X0L108: packed check of the Fourier coefficients `q i n`, `n ≤ 703` (s2; s1's Exp pattern, split:
literal packed series `vtab` checked residue-block-wise (`SFScanS2X0L108V*`), one form per module
(`SFScanS2X0L108E*`)) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.S2X0L108
open Paper60.OggPort.Scan.Mixed

theorem expanded (i : Fin 10) : ∀ n : Fin (703 + 1), jet e (w i) n = q i n := by
  fin_cases i
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3
  · exact expanded4
  · exact expanded5
  · exact expanded6
  · exact expanded7
  · exact expanded8
  · exact expanded9

end Paper60.SFScan.S2X0L108
