import SectionEightFive48B
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 48, subgroup 0x820000000082 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level48B
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 48) (n : Fin 321), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 19) : ∀ n : Fin 321, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 320) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 320)
  all_goals revert i; decide +kernel

private def auxTable : Fin 19 → List ℤ :=
  ![[0, 829440, 3317760, -8110080, -921600, 4147200, 5253120, 3686400, -9031680, -11704320, 921600, 21473280, -368640],
  [0, 645120, 1290240, -3686400, -460800, 1935360, 2764800, 1382400, -4515840, -5621760, 460800, 10506240, -645120],
  [0, 737280, 921600, -3225600, -737280, 2027520, 2764800, 921600, -4055040, -5345280, 737280, 9768960, -737280],
  [0, 645120, 829440, -2856960, -552960, 1658880, 2396160, 829440, -3594240, -4515840, 645120, 8478720, -645120],
  [0, 368640, 829440, -2304000, -368640, 1290240, 1751040, 829440, -2764800, -3594240, 368640, 6543360, -368640],
  [0, -276480, -829440, 2119680, 368640, -1198080, -1474560, -829440, 2396160, 3225600, -368640, -5806080, 184320],
  [0, -368640, -921600, 2488320, 368640, -1290240, -1843200, -1013760, 2949120, 3686400, -368640, -6912000, 368640],
  [0, -276480, -1105920, 2672640, 460800, -1474560, -1751040, -1198080, 2949120, 4055040, -460800, -7280640, 92160],
  [0, -184320, -1290240, 2949120, 184320, -1382400, -1751040, -1474560, 3133440, 4055040, -184320, -7464960, 0],
  [0, 276480, 184320, -921600, -184320, 552960, 921600, 184320, -1290240, -1566720, 276480, 2949120, -368640],
  [0, 184320, 184320, -737280, -184320, 460800, 645120, 184320, -921600, -1198080, 184320, 2304000, -184320],
  [0, -276480, -1474560, 3502080, 460800, -1843200, -2211840, -1658880, 3778560, 5068800, -460800, -9216000, 0],
  [0, 0, 184320, -368640, 0, 184320, 184320, 184320, -368640, -460800, 0, 829440, 0],
  [0, 0, 184320, -276480, 92160, 0, 92160, 184320, -276480, -276480, -92160, 552960, -92160],
  [0, 0, 92160, -184320, 0, 92160, 92160, 92160, -184320, -276480, 0, 460800, 0],
  [0, 92160, 0, -184320, 0, 92160, 184320, 0, -276480, -276480, 92160, 552960, -184320],
  [0, 92160, 0, -92160, 0, 0, 184320, -92160, -184320, -184320, 0, 368640, -184320],
  [0, -368640, -1658880, 3962880, 460800, -2027520, -2488320, -1843200, 4331520, 5713920, -460800, -10414080, 92160],
  [0, 0, 0, 0, 92160, -92160, 0, 0, 0, 92160, -92160, -92160, 0]]

private def aux (i : Fin 19) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 19) :
    ∀ n : Fin 13, jet (dilate e 29) (w i) n = aux i n := by
  apply verify (k := 13) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 29) (w i) (aux i)
    (series radius 12) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 12)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 65),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 19) (n : Fin 65) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 29) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 29) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 19) :
    ∀ n : Fin 65, jet (dilate e 5) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 65) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 5) (w i)
    (fun n => ∑ j, D j i * q j n) (series radius 64)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 64)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Five.Level48B
