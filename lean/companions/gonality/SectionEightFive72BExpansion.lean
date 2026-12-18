import SectionEightFive72B
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 72, subgroup 0x8000a00028000a0002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level72B
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 72) (n : Fin 361), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 21) : ∀ n : Fin 361, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 360) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 360)
  all_goals revert i; decide +kernel

private def auxTable : Fin 21 → List ℤ :=
  ![[0, 39481344, 0, -104509440, 0, 46448640, 0, 11612160, 0, 127733760, 0, -162570240, 0, -46448640, 0],
  [0, 0, 11612160, 0, 0, 0, -18579456, 0, 0, 0, 9289728, 0, 0, 0, -27869184],
  [0, 34836480, 0, -90574848, 0, 44126208, 0, 6967296, 0, 109154304, 0, -137023488, 0, -41803776, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -2322432, 0, 0, 0, 2322432, 0, 0],
  [0, 27869184, 0, -69672960, 0, 30191616, 0, 9289728, 0, 85929984, 0, -111476736, 0, -32514048, 0],
  [0, 0, 9289728, 0, 0, 0, -13934592, 0, 0, 0, 4644864, 0, 0, 0, -18579456],
  [0, 23224320, 0, -62705664, 0, 30191616, 0, 4644864, 0, 76640256, 0, -92897280, 0, -27869184, 0],
  [0, 0, 0, 0, 2322432, 0, 0, 0, -2322432, 0, 0, 0, -2322432, 0, 0],
  [0, 16257024, 0, -44126208, 0, 18579456, 0, 6967296, 0, 53415936, 0, -69672960, 0, -18579456, 0],
  [0, 0, 4644864, 0, 0, 0, -6967296, 0, 0, 0, 2322432, 0, 0, 0, -11612160],
  [0, 16257024, 0, -41803776, 0, 20901888, 0, 2322432, 0, 48771072, 0, -60383232, 0, -18579456, 0],
  [0, 9289728, 0, -23224320, 0, 9289728, 0, 4644864, 0, 30191616, 0, -41803776, 0, -11612160, 0],
  [0, 0, 2322432, 0, 0, 0, -4644864, 0, 0, 0, 2322432, 0, 0, 0, -4644864],
  [0, 9289728, 0, -25546752, 0, 13934592, 0, 0, 0, 30191616, 0, -34836480, 0, -11612160, 0],
  [0, 4644864, 0, -13934592, 0, 4644864, 0, 4644864, 0, 16257024, 0, -23224320, 0, -4644864, 0],
  [0, 0, 2322432, 0, 0, 0, -2322432, 0, 0, 0, 0, 0, 0, 0, -4644864],
  [0, 4644864, 0, -13934592, 0, 6967296, 0, 0, 0, 16257024, 0, -18579456, 0, -4644864, 0],
  [0, 2322432, 0, -4644864, 0, 2322432, 0, 0, 0, 6967296, 0, -9289728, 0, -2322432, 0],
  [0, 2322432, 0, -6967296, 0, 4644864, 0, 0, 0, 6967296, 0, -9289728, 0, -2322432, 0],
  [0, 0, 0, -2322432, 0, 0, 0, 2322432, 0, 2322432, 0, -4644864, 0, 0, 0],
  [0, 0, 0, -2322432, 0, 2322432, 0, 0, 0, 2322432, 0, -2322432, 0, 0, 0]]

private def aux (i : Fin 21) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 21) :
    ∀ n : Fin 15, jet (dilate e 29) (w i) n = aux i n := by
  apply verify (k := 15) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 29) (w i) (aux i)
    (series radius 14) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 14)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 73),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 21) (n : Fin 73) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 29) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 29) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 21) :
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

end Paper60.OggPort.Scan.Five.Level72B
