import SFScanR373EData
import SectionEightFiveSeries

/-! # R373E: packed check of the Fourier coefficients `q i n`, `n ≤ 124` (s1, generated) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.R373E
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Three.Packed Paper60.OggPort.Scan.Five

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 37) (n : Fin 125), |fourier i n| ≤ 65536 :=
  Paper60.OggPort.Scan.Five.digits (by decide)

theorem expanded (i : Fin 2) : ∀ n : Fin (124 + 1), jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 124) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 124)
  all_goals revert i; decide +kernel

end Paper60.SFScan.R373E
