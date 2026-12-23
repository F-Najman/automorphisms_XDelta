import SectionEightFive48A
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 48, subgroup 0x800080020002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level48A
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
  ![[0, -92160, -1198080, -1474560, 1105920, 460800, 1658880, -1013760, 2304000, -1382400, 276480, 3962880, 1751040],
  [0, 276480, -1198080, -1013760, 737280, 276480, 1290240, -552960, 1382400, -1198080, 0, 2949120, 1751040],
  [0, 552960, -921600, -1013760, 0, 737280, 737280, -184320, 1105920, -1105920, -552960, 2396160, 2211840],
  [0, -92160, -829440, -829440, 829440, 92160, 1198080, -645120, 1382400, -921600, 368640, 2488320, 921600],
  [0, 184320, -737280, -737280, 368640, 368640, 737280, -368640, 1013760, -829440, -92160, 2027520, 1290240],
  [0, 460800, -737280, -460800, 0, 276480, 460800, 0, 460800, -645120, -184320, 1290240, 1382400],
  [0, -184320, -368640, -645120, 552960, 184320, 737280, -552960, 1013760, -552960, 184320, 1658880, 552960],
  [0, 184320, -460800, -368640, 184320, 92160, 460800, -92160, 460800, -460800, -92160, 1013760, 737280],
  [0, 184320, -276480, -368640, 0, 276480, 184320, -92160, 460800, -368640, -276480, 829440, 829440],
  [0, -92160, -276480, -276480, 368640, 0, 460800, -276480, 460800, -276480, 184320, 829440, 184320],
  [0, 92160, -184320, -276480, 0, 184320, 184320, -92160, 368640, -276480, -92160, 645120, 460800],
  [0, 0, -92160, -184320, 0, 184320, 92160, -92160, 184320, -92160, 0, 460800, 368640],
  [0, -184320, 0, -276480, 184320, 184320, 184320, -276480, 460800, -92160, 92160, 552960, 92160],
  [0, 92160, -92160, -92160, 0, 0, 92160, 0, 92160, -92160, -92160, 184320, 184320],
  [0, -92160, 92160, -184320, 0, 184320, 0, -92160, 184320, 0, -92160, 276480, 184320],
  [0, -92160, 0, -92160, 92160, 0, 92160, -92160, 184320, 0, 92160, 184320, 0],
  [0, 0, 0, -92160, 0, 92160, 0, -92160, 92160, 0, 0, 184320, 92160],
  [0, -92160, 92160, -92160, 0, 92160, 0, -92160, 184320, 0, 0, 92160, 0],
  [0, -92160, 92160, -92160, 0, 92160, 0, -92160, 92160, 92160, 0, 92160, 0]]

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

end Paper60.OggPort.Scan.Five.Level48A
