import SectionEightThree56A
import SectionEightThreePacked

/-! # Packed coefficient and operator checks at level 56, subgroup 0x80828282828202 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Three.Level56A
open Mixed Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 56) (n : Fin 97), |fourier i n| ≤ 65536 :=
  by decide +kernel

theorem expanded (i : Fin 11) : ∀ n : Fin 97, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fun j => pack radius 97 (fourier j)) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private def auxTable : Fin 11 → List ℤ :=
  ![[0, 0, -50176, 50176, -25088, -50176, 100352, 0, 25088, -25088, 0],
  [0, 50176, -25088, -50176, -50176, 50176, 0, 0, 50176, -50176, 0],
  [0, -25088, -75264, 100352, 25088, -100352, 150528, -25088, -25088, -25088, 0],
  [0, 0, -25088, 50176, 0, -50176, 50176, 0, -25088, 0, 0],
  [0, 0, 0, -25088, 0, 25088, 0, 0, 0, 0, 0],
  [0, 25088, -25088, -25088, -25088, 25088, 25088, 0, 25088, -25088, 0],
  [0, -25088, -25088, 50176, 75264, -100352, 50176, 0, -75264, 75264, 0],
  [0, 0, -25088, 50176, -25088, -50176, 50176, 0, 0, 0, 0],
  [0, 25088, 0, -50176, -25088, 50176, 0, 0, 25088, -50176, 0],
  [0, 25088, 25088, -50176, -25088, 75264, -50176, 0, 25088, -25088, -25088],
  [0, -25088, -25088, 50176, 0, -50176, 50176, 0, 0, 25088, 0]]

private def aux (i : Fin 11) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 11) :
    ∀ n : Fin 11, jet (dilate e 19) (w i) n = aux i n := by
  apply verify (k := 11) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 19) (w i) (aux i)
    (fun j => pack radius 11 (fourier j)) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 33),
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * aux i (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 11) (n : Fin 33) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 19) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 19) (w i) (n.val / 3) = aux i (n.val / 3) :=
    inverseSeries i ⟨n.val / 3, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 11) :
    ∀ n : Fin 33, jet (dilate e 3) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 33) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 3) (w i)
    (fun n => ∑ j, D j i * q j n) (fun j => pack radius 33 (fourier j))
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Three.Level56A
