import SectionEightFive84A
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 84, subgroup 0x8000208a08020a2080002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level84A
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 84) (n : Fin 321), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 8) : ∀ n : Fin 321, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 320) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 320)
  all_goals revert i; decide +kernel

private def auxTable : Fin 8 → List ℤ :=
  ![[0, -56448, 0, 0, 0, 0, 0, 0, 0, -56448, -112896, 0, 112896],
  [0, 0, -56448, 0, 0, 0, 0, 0, 0, 0, 0, 56448, 0],
  [0, 0, 0, -56448, 0, 0, 0, 0, 0, 0, 0, 0, -112896],
  [0, 0, 0, 0, -56448, 0, 0, 0, 0, 0, 56448, 56448, -56448],
  [0, 0, 0, 0, 0, -56448, 0, 0, 0, 0, 112896, 0, -56448],
  [0, 0, 0, 0, 0, 0, -56448, 0, 0, 0, 225792, 0, -169344],
  [0, 0, 0, 0, 0, 0, 0, -56448, 0, 0, 112896, 0, -112896],
  [0, 0, 0, 0, 0, 0, 0, 0, -56448, 0, -56448, 0, 56448]]

private def aux (i : Fin 8) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 8) :
    ∀ n : Fin 13, jet (dilate e 17) (w i) n = aux i n := by
  apply verify (k := 13) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 17) (w i) (aux i)
    (series radius 12) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 12)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 65),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 8) (n : Fin 65) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 17) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 17) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 8) :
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

end Paper60.OggPort.Scan.Five.Level84A
