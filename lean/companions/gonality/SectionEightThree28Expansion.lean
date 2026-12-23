import SectionEightThree28
import SectionEightThreePacked

/-! # Packed coefficient and operator checks at level 28, subgroup 0x8000002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Three.Level28
open Mixed Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 28) (n : Fin 145), |fourier i n| ≤ 65536 :=
  by decide +kernel

theorem expanded (i : Fin 10) : ∀ n : Fin 145, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fun j => pack radius 145 (fourier j)) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private def auxTable : Fin 10 → List ℤ :=
  ![[0, -84672, 18816, 235200, -150528, -112896, -9408, 103488, 282240, -47040, -18816, -385728, 0, 319872, -56448, -141120, -225792],
  [0, -56448, 0, 188160, -103488, -103488, 0, 65856, 188160, -28224, 9408, -291648, 18816, 244608, -47040, -112896, -141120],
  [0, -56448, 18816, 141120, -94080, -56448, -9408, 56448, 169344, -37632, -18816, -216384, 0, 206976, -28224, -84672, -141120],
  [0, -37632, 9408, 103488, -65856, -56448, 0, 56448, 112896, -18816, -9408, -178752, 9408, 150528, -28224, -65856, -103488],
  [0, -18816, 0, 65856, -37632, -37632, 0, 18816, 75264, -9408, 0, -103488, 0, 94080, -18816, -28224, -56448],
  [0, -9408, -9408, 47040, -18816, -28224, 9408, 9408, 37632, -9408, 9408, -65856, 0, 56448, -9408, -28224, -18816],
  [0, -18816, 18816, 28224, -37632, 0, -9408, 18816, 56448, -18816, -18816, -47040, 0, 56448, 0, -28224, -56448],
  [0, -9408, 9408, 18816, -18816, -9408, -9408, 18816, 28224, -9408, -9408, -37632, 9408, 37632, 9408, -18816, -37632],
  [0, -9408, 18816, 0, -18816, 9408, -9408, 9408, 18816, -9408, -18816, 0, 0, 18816, 9408, -9408, -28224],
  [0, 9408, -9408, -9408, 9408, 0, 9408, -9408, -18816, 0, 9408, 18816, 0, -18816, 0, 9408, 28224]]

private def aux (i : Fin 10) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 10) :
    ∀ n : Fin 17, jet (dilate e 19) (w i) n = aux i n := by
  apply verify (k := 17) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 19) (w i) (aux i)
    (fun j => pack radius 17 (fourier j)) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fun _ => rfl)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * aux i (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 10) (n : Fin 49) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 19) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 19) (w i) (n.val / 3) = aux i (n.val / 3) :=
    inverseSeries i ⟨n.val / 3, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 10) :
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

end Paper60.OggPort.Scan.Three.Level28
