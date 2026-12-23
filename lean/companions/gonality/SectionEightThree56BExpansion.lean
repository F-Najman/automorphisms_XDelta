import SectionEightThree56B
import SectionEightThreePacked

/-! # Packed coefficient and operator checks at level 56, subgroup 0x800a002800a002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Three.Level56B
open Mixed Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 56) (n : Fin 145), |fourier i n| ≤ 65536 :=
  by decide +kernel

theorem expanded (i : Fin 13) : ∀ n : Fin 145, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fun j => pack radius 145 (fourier j)) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private def auxTable : Fin 13 → List ℤ :=
  ![[0, 903168, 0, 1204224, 0, -1053696, 0, -2709504, 0, 301056, 0, 903168, 0, 0, 0, 301056, 0],
  [0, 0, -150528, 0, 0, 0, 602112, 0, 0, 0, -903168, 0, 0, 0, 451584, 0, 0],
  [0, 903168, 0, 903168, 0, -1053696, 0, -2408448, 0, 602112, 0, 903168, 0, -150528, 0, 301056, 0],
  [0, 0, 0, 0, 150528, 0, 0, 0, -150528, 0, 0, 0, -301056, 0, 0, 0, 150528],
  [0, 451584, 0, 602112, 0, -451584, 0, -1505280, 0, 0, 0, 602112, 0, 301056, 0, 301056, 0],
  [0, 0, -150528, 0, 0, 0, 451584, 0, 0, 0, -451584, 0, 0, 0, 150528, 0, 0],
  [0, 602112, 0, 602112, 0, -602112, 0, -1655808, 0, 301056, 0, 602112, 0, -301056, 0, 301056, 0],
  [0, 150528, 0, 301056, 0, -150528, 0, -602112, 0, -150528, 0, 301056, 0, 301056, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 150528, 0, 0, 0, -301056, 0, 0, 0, 0, 0, 0],
  [0, 451584, 0, 301056, 0, -602112, 0, -903168, 0, 451584, 0, 301056, 0, -301056, 0, 150528, 0],
  [0, 0, 0, 150528, 0, 0, 0, -150528, 0, -150528, 0, 0, 0, 150528, 0, 0, 0],
  [0, 150528, 0, 150528, 0, -150528, 0, -451584, 0, 150528, 0, 150528, 0, -150528, 0, 150528, 0],
  [0, 150528, 0, 0, 0, -150528, 0, -150528, 0, 150528, 0, 0, 0, -150528, 0, 0, 0]]

private def aux (i : Fin 13) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 13) :
    ∀ n : Fin 17, jet (dilate e 19) (w i) n = aux i n := by
  apply verify (k := 17) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 19) (w i) (aux i)
    (fun j => pack radius 17 (fourier j)) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * aux i (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 13) (n : Fin 49) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 19) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 19) (w i) (n.val / 3) = aux i (n.val / 3) :=
    inverseSeries i ⟨n.val / 3, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 13) :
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

end Paper60.OggPort.Scan.Three.Level56B
