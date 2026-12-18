import SectionEightThree64
import SectionEightThreePacked

/-! # Packed coefficient and operator checks at level 64, subgroup 0x8002800280028002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Three.Level64
open Mixed Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 64) (n : Fin 193), |fourier i n| ≤ 65536 :=
  by decide +kernel

theorem expanded (i : Fin 13) : ∀ n : Fin 193, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fun j => pack radius 193 (fourier j)) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private def auxTable : Fin 13 → List ℤ :=
  ![[0, -655360, 0, 0, 0, 0, 0, 0, 0, 983040, 0, 0, 0, 0, 0, 0, 0, 2621440, 0, 0, 0, 0],
  [0, 0, 327680, 0, 0, 0, 0, 0, 0, 0, -655360, 0, 0, 0, 0, 0, 0, 0, -983040, 0, 0, 0],
  [0, 0, 0, -327680, 0, 0, 0, 983040, 0, 0, 0, -983040, 0, 0, 0, 0, 0, 0, 0, 1638400, 0, 0],
  [0, 0, 0, 0, 327680, 0, 0, 0, -655360, 0, 0, 0, 0, 0, 0, 0, 655360, 0, 0, 0, -655360, 0],
  [0, -983040, 0, 0, 0, 1310720, 0, 0, 0, 0, 0, 0, 0, -983040, 0, 0, 0, 3932160, 0, 0, 0, -1966080],
  [0, 0, 327680, 0, 0, 0, -327680, 0, 0, 0, -327680, 0, 0, 0, 655360, 0, 0, 0, -1310720, 0, 0, 0],
  [0, 0, 0, -327680, 0, 0, 0, 655360, 0, 0, 0, -655360, 0, 0, 0, 327680, 0, 0, 0, 1638400, 0, 0],
  [0, 0, 0, 0, 327680, 0, 0, 0, -327680, 0, 0, 0, -327680, 0, 0, 0, 0, 0, 0, 0, -327680, 0],
  [0, -327680, 0, 0, 0, 0, 0, 0, 0, 655360, 0, 0, 0, 0, 0, 0, 0, 655360, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 327680, 0, 0, 0, -655360, 0, 0, 0, 0, 0, 0, 0, 655360, 0, 0],
  [0, -327680, 0, 0, 0, 327680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1310720, 0, 0, 0, -655360],
  [0, 0, 327680, 0, 0, 0, -327680, 0, 0, 0, -327680, 0, 0, 0, 327680, 0, 0, 0, -655360, 0, 0, 0],
  [0, -327680, 0, 0, 0, 655360, 0, 0, 0, -327680, 0, 0, 0, -327680, 0, 0, 0, 1310720, 0, 0, 0, -983040]]

private def aux (i : Fin 13) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 13) :
    ∀ n : Fin 22, jet (dilate e 43) (w i) n = aux i n := by
  apply verify (k := 22) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 43) (w i) (aux i)
    (fun j => pack radius 22 (fourier j)) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 65),
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * aux i (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 13) (n : Fin 65) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 43) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 43) (w i) (n.val / 3) = aux i (n.val / 3) :=
    inverseSeries i ⟨n.val / 3, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 13) :
    ∀ n : Fin 65, jet (dilate e 3) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 65) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 3) (w i)
    (fun n => ∑ j, D j i * q j n) (fun j => pack radius 65 (fourier j))
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Three.Level64
