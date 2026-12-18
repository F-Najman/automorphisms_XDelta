import SectionEightFive36
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 36, subgroup 0x800000002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level36
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 36) (n : Fin 361), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 17) : ∀ n : Fin 361, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 360) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 360)
  all_goals revert i; decide +kernel

private def auxTable : Fin 17 → List ℤ :=
  ![[0, 3011904, -2757888, -943488, 2903040, -1088640, -1669248, -2685312, 362880, -508032, -580608, 1233792, 653184, -1596672, 4499712],
  [0, 2395008, -2177280, -834624, 2358720, -762048, -1524096, -2032128, 508032, -616896, -471744, 979776, 580608, -1342656, 3411072],
  [0, 2068416, -1850688, -689472, 1995840, -798336, -1124928, -1814400, 181440, -254016, -399168, 798336, 471744, -1052352, 3048192],
  [0, 1596672, -1451520, -544320, 1560384, -471744, -1052352, -1378944, 362880, -435456, -290304, 653184, 362880, -979776, 2286144],
  [0, 1270080, -1197504, -362880, 1233792, -471744, -725760, -1124928, 217728, -217728, -254016, 544320, 254016, -725760, 1923264],
  [0, 907200, -834624, -326592, 907200, -217728, -653184, -762048, 290304, -362880, -181440, 399168, 217728, -580608, 1233792],
  [0, 762048, -725760, -217728, 725760, -254016, -435456, -653184, 145152, -181440, -145152, 326592, 145152, -471744, 1161216],
  [0, 471744, -471744, -145152, 471744, -72576, -399168, -362880, 290304, -290304, -108864, 217728, 72576, -399168, 653184],
  [0, 362880, -362880, -72576, 326592, -108864, -217728, -326592, 145152, -145152, -72576, 181440, 36288, -254016, 544320],
  [0, 217728, -217728, -72576, 217728, 0, -217728, -181440, 181440, -181440, -36288, 108864, 36288, -181440, 254016],
  [0, 145152, -181440, 0, 145152, -36288, -108864, -108864, 108864, -108864, -36288, 72576, 0, -145152, 254016],
  [0, 36288, -72576, 0, 36288, 72576, -108864, 0, 181440, -181440, 0, 36288, 0, -145152, 0],
  [0, 36288, -72576, 36288, 0, 36288, -36288, -36288, 108864, -108864, 0, 36288, -36288, -108864, 72576],
  [0, -36288, 0, 36288, -36288, 72576, -72576, 72576, 145152, -145152, 0, 0, 0, -72576, -72576],
  [0, -36288, 0, 36288, -36288, 72576, -36288, 36288, 108864, -108864, 0, 0, -36288, -72576, -36288],
  [0, -36288, 0, 36288, -36288, 36288, 0, 36288, 72576, -36288, 0, 0, -36288, -36288, -36288],
  [0, -36288, 36288, 0, -36288, 36288, 0, 36288, 36288, -36288, 0, 0, 0, 0, -108864]]

private def aux (i : Fin 17) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 17) :
    ∀ n : Fin 15, jet (dilate e 29) (w i) n = aux i n := by
  apply verify (k := 15) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 29) (w i) (aux i)
    (series radius 14) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 14)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 73),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 17) (n : Fin 73) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 29) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 29) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 17) :
    ∀ n : Fin 73, jet (dilate e 5) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 73) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 5) (w i)
    (fun n => ∑ j, D j i * q j n) (series radius 72)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 72)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Five.Level36
