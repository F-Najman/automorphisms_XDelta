import SFScanT48i4Data
import SectionEightFiveSeries

/-! # T48i4: packed check of the Fourier coefficients `q i n`, `n ≤ 555` (s1, generated) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T48i4
open Paper60.OggPort.Scan.Mixed Paper60.OggPort.Scan.Three.Packed Paper60.OggPort.Scan.Five

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 48) (n : Fin 556), |fourier i n| ≤ 65536 :=
  Paper60.OggPort.Scan.Five.digits (by decide)

private theorem expanded_0 : ∀ n : Fin (555 + 1), jet e (w 0) n = q 0 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 0) (q 0)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_1 : ∀ n : Fin (555 + 1), jet e (w 1) n = q 1 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 1) (q 1)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_2 : ∀ n : Fin (555 + 1), jet e (w 2) n = q 2 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 2) (q 2)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_3 : ∀ n : Fin (555 + 1), jet e (w 3) n = q 3 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 3) (q 3)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_4 : ∀ n : Fin (555 + 1), jet e (w 4) n = q 4 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 4) (q 4)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_5 : ∀ n : Fin (555 + 1), jet e (w 5) n = q 5 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 5) (q 5)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_6 : ∀ n : Fin (555 + 1), jet e (w 6) n = q 6 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 6) (q 6)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_7 : ∀ n : Fin (555 + 1), jet e (w 7) n = q 7 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 7) (q 7)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_8 : ∀ n : Fin (555 + 1), jet e (w 8) n = q 8 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 8) (q 8)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_9 : ∀ n : Fin (555 + 1), jet e (w 9) n = q 9 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 9) (q 9)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_10 : ∀ n : Fin (555 + 1), jet e (w 10) n = q 10 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 10) (q 10)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_11 : ∀ n : Fin (555 + 1), jet e (w 11) n = q 11 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 11) (q 11)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

private theorem expanded_12 : ∀ n : Fin (555 + 1), jet e (w 12) n = q 12 n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w 12) (q 12)
    (series radius 555) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 555)
  all_goals decide +kernel

theorem expanded (i : Fin 13) : ∀ n : Fin (555 + 1), jet e (w i) n = q i n := by
  fin_cases i
  · exact expanded_0
  · exact expanded_1
  · exact expanded_2
  · exact expanded_3
  · exact expanded_4
  · exact expanded_5
  · exact expanded_6
  · exact expanded_7
  · exact expanded_8
  · exact expanded_9
  · exact expanded_10
  · exact expanded_11
  · exact expanded_12

end Paper60.SFScan.T48i4
