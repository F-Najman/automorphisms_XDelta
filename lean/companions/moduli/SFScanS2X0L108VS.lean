import SFScanS2X0L108Data
import SFScanS2X0L108V0
import SFScanS2X0L108V1
import SFScanS2X0L108V2
import SFScanS2X0L108V3
import SFScanS2X0L108V4
import SFScanS2X0L108V5
import SFScanS2X0L108V6
import SFScanS2X0L108V7
import SFScanS2X0L108V8

/-! # X0L108: the literal packed series equal the library's `series` (s2) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.S2X0L108
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Three.Packed Paper60.OggPort.Scan.Five

def radius : ℤ := 2^96

theorem digits : ∀ (i : ZMod 108) (n : Fin 704), |fourier i n| ≤ 262144 :=
  Paper60.OggPort.Scan.Five.digits_le (D := 262144) (by decide)

theorem vtab_series (i : ZMod 108) : vtab i = series radius 703 i := by
  have hi := i.val_lt
  have h : i.val / 12 = 0 ∨ i.val / 12 = 1 ∨ i.val / 12 = 2 ∨ i.val / 12 = 3 ∨ i.val / 12 = 4 ∨ i.val / 12 = 5 ∨ i.val / 12 = 6 ∨ i.val / 12 = 7 ∨ i.val / 12 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h
  · exact vblock0 i h
  · exact vblock1 i h
  · exact vblock2 i h
  · exact vblock3 i h
  · exact vblock4 i h
  · exact vblock5 i h
  · exact vblock6 i h
  · exact vblock7 i h
  · exact vblock8 i h

theorem vtab_pack (i : ZMod 108) : vtab i = pack radius 704 (fourier i) :=
  (vtab_series i).trans (series_eq radius 703 i)

end Paper60.SFScan.S2X0L108
