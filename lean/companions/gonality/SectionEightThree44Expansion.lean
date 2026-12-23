import SectionEightThree44
import SectionEightThreePacked

/-! # Packed coefficient and operator checks at level 44, subgroup 0x80000a00002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Three.Level44
open Mixed Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 44) (n : Fin 181), |fourier i n| ≤ 65536 :=
  by decide +kernel

theorem expanded (i : Fin 16) : ∀ n : Fin 181, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fun j => pack radius 181 (fourier j)) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private def auxTable : Fin 16 → List ℤ :=
  ![[0, 684182400, 0, -669778560, 0, -633768960, 0, 129634560, 0, 1706855040, 0, -1591624320, 0, -1642037760, 0, 604961280, 0, 1966124160, 0, 302480640, 0],
  [0, 0, -36009600, 0, 64817280, 0, -7201920, 0, -57615360, 0, 57615360, 0, -28807680, 0, 57615360, 0, 14403840, 0, -50413440, 0, -79221120],
  [0, 504134400, 0, -496932480, 0, -468124800, 0, 100826880, 0, 1267537920, 0, -1173912960, 0, -1217124480, 0, 439317120, 0, 1447585920, 0, 223259520, 0],
  [0, 0, -14403840, 0, 36009600, 0, -14403840, 0, -28807680, 0, 28807680, 0, -21605760, 0, 28807680, 0, 0, 0, 0, 0, -36009600],
  [0, 360096000, 0, -352894080, 0, -338490240, 0, 72019200, 0, 900240000, 0, -828220800, 0, -864230400, 0, 316884480, 0, 1029874560, 0, 144038400, 0],
  [0, 0, -21605760, 0, 36009600, 0, 0, 0, -28807680, 0, 28807680, 0, -21605760, 0, 28807680, 0, 7201920, 0, -21605760, 0, -36009600],
  [0, 244865280, 0, -237663360, 0, -230461440, 0, 50413440, 0, 604961280, 0, -568951680, 0, -583355520, 0, 216057600, 0, 698586240, 0, 108028800, 0],
  [0, 0, 0, 0, 7201920, 0, -14403840, 0, 0, 0, 14403840, 0, -7201920, 0, 0, 0, -7201920, 0, 14403840, 0, -14403840],
  [0, 158442240, 0, -158442240, 0, -144038400, 0, 36009600, 0, 388903680, 0, -367297920, 0, -374499840, 0, 136836480, 0, 446519040, 0, 72019200, 0],
  [0, 0, -7201920, 0, 14403840, 0, 0, 0, -14403840, 0, 7201920, 0, -7201920, 0, 14403840, 0, 7201920, 0, -14403840, 0, -14403840],
  [0, 100826880, 0, -100826880, 0, -93624960, 0, 28807680, 0, 237663360, 0, -230461440, 0, -223259520, 0, 79221120, 0, 273672960, 0, 50413440, 0],
  [0, 57615360, 0, -57615360, 0, -50413440, 0, 14403840, 0, 129634560, 0, -129634560, 0, -122432640, 0, 43211520, 0, 151240320, 0, 28807680, 0],
  [0, 28807680, 0, -28807680, 0, -28807680, 0, 14403840, 0, 64817280, 0, -72019200, 0, -57615360, 0, 21605760, 0, 79221120, 0, 14403840, 0],
  [0, 0, 7201920, 0, -7201920, 0, -7201920, 0, 7201920, 0, 0, 0, 0, 0, -14403840, 0, 0, 0, 14403840, 0, 7201920],
  [0, 14403840, 0, -14403840, 0, -14403840, 0, 7201920, 0, 28807680, 0, -28807680, 0, -28807680, 0, 7201920, 0, 36009600, 0, 7201920, 0],
  [0, 7201920, 0, -7201920, 0, -7201920, 0, 7201920, 0, 7201920, 0, -14403840, 0, -7201920, 0, 0, 0, 14403840, 0, 7201920, 0]]

private def aux (i : Fin 16) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 16) :
    ∀ n : Fin 21, jet (dilate e 15) (w i) n = aux i n := by
  apply verify (k := 21) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 15) (w i) (aux i)
    (fun j => pack radius 21 (fourier j)) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 61),
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * aux i (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 16) (n : Fin 61) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 15) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 15) (w i) (n.val / 3) = aux i (n.val / 3) :=
    inverseSeries i ⟨n.val / 3, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 16) :
    ∀ n : Fin 61, jet (dilate e 3) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 61) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 3) (w i)
    (fun n => ∑ j, D j i * q j n) (fun j => pack radius 61 (fourier j))
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Three.Level44
