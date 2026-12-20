import SectionEightFive108B
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 108, subgroup 0x802802802802802802802802802 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level108B
open Mixed Three Packed

private def radius : ℤ := 2^96

private theorem digits : ∀ (i : ZMod 108) (n : Fin 361), |fourier i n| ≤ 262144 :=
  Five.digits_le (D := 262144) (by decide)

theorem expanded (i : Fin 6) : ∀ n : Fin 361, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 360) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 360)
  all_goals revert i; decide +kernel

private def auxTable : Fin 6 → List ℤ :=
  ![[0, -139968, 0, 0, -46656, 0, 0, 0, 0, 0, 139968, 0, 0, -93312, 0],
  [0, 0, 139968, 0, 0, 0, 0, 0, 186624, 0, 0, 0, 0, 0, -139968],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -139968, 0, 0, 46656, 0],
  [0, 0, -46656, 0, 0, -46656, 0, 0, -46656, 0, 0, 0, 0, 0, 93312],
  [0, 0, -93312, 0, 0, 0, 0, 0, -139968, 0, 0, 0, 0, 0, 93312],
  [0, 46656, 0, 0, 0, 0, 0, 0, 0, 0, -46656, 0, 0, 46656, 0]]

private def aux (i : Fin 6) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 6) :
    ∀ n : Fin 15, jet (dilate e 65) (w i) n = aux i n := by
  apply verify (k := 15) (R := radius) (B := 262144) (W := 2^30) (Q := 2^50)
    (dilate e 65) (w i) (aux i)
    (series radius 14) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 14)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 73),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 6) (n : Fin 73) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 65) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 65) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 6) :
    ∀ n : Fin 73, jet (dilate e 5) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 73) (R := radius) (B := 262144) (W := 2^30) (Q := 2^50)
    (dilate e 5) (w i)
    (fun n => ∑ j, D j i * q j n) (series radius 72)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 72)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Five.Level108B
