import SectionEightThree40A
import SectionEightThreePacked

/-! # Packed coefficient and operator checks at level 40, subgroup 0x8020000802 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Three.Level40A
open Mixed Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 40) (n : Fin 145), |fourier i n| ≤ 65536 :=
  by decide +kernel

theorem expanded (i : Fin 8) : ∀ n : Fin 145, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fun j => pack radius 145 (fourier j)) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private def auxTable : Fin 8 → List ℤ :=
  ![[0, 25600, -25600, 0, 0, 12800, -25600, 0, 0, 12800, 0, -51200, 51200, -12800, 0, -25600, 51200],
  [0, 25600, -12800, 0, 0, 0, -25600, 0, 0, 0, -12800, -51200, 25600, 0, 0, 0, 51200],
  [0, 25600, -25600, -25600, 25600, 12800, -25600, -12800, 25600, 38400, -25600, -38400, 25600, 0, -25600, 0, 25600],
  [0, 25600, -12800, -25600, 12800, 0, -25600, 0, 25600, 25600, -25600, -25600, 25600, 0, -25600, 0, 25600],
  [0, 12800, 0, 0, 0, 0, -25600, 0, 0, 0, 0, -25600, 0, -12800, 0, 0, 51200],
  [0, 12800, -12800, 0, 0, 12800, -12800, 0, 0, 0, -12800, -25600, 25600, -12800, 12800, -25600, 25600],
  [0, 12800, 0, -12800, 0, 0, -25600, 0, 25600, 12800, 0, -12800, 0, -12800, -25600, 12800, 25600],
  [0, 12800, -12800, -12800, 12800, 12800, -12800, -12800, 12800, 12800, -25600, -12800, 25600, 0, 0, 0, 0]]

private def aux (i : Fin 8) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 8) :
    ∀ n : Fin 17, jet (dilate e 27) (w i) n = aux i n := by
  apply verify (k := 17) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 27) (w i) (aux i)
    (fun j => pack radius 17 (fourier j)) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * aux i (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 8) (n : Fin 49) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 27) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 27) (w i) (n.val / 3) = aux i (n.val / 3) :=
    inverseSeries i ⟨n.val / 3, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 8) :
    ∀ n : Fin 49, jet (dilate e 3) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 49) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 3) (w i)
    (fun n => ∑ j, D j i * q j n) (fun j => pack radius 49 (fourier j))
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Three.Level40A
