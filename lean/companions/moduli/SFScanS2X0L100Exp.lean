import SFScanS2X0L100Data
import SectionEightFiveSeries

/-! # X0L100: packed check of the Fourier coefficients `q i n`, `n ≤ 333` (s2 from s1's generator, generated) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.S2X0L100
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Three.Packed Paper60.OggPort.Scan.Five

private def radius : ℤ := 2^96

private theorem digits : ∀ (i : ZMod 100) (n : Fin 334), |fourier i n| ≤ 262144 :=
  Paper60.OggPort.Scan.Five.digits_le (D := 262144) (by decide)

theorem expanded (i : Fin 7) : ∀ n : Fin (333 + 1), jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 333) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 333)
  all_goals revert i; decide +kernel

end Paper60.SFScan.S2X0L100
