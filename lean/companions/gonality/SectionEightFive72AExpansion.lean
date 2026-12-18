import SectionEightFive72A
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 72, subgroup 0x820082820082820082 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level72A
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 72) (n : Fin 241), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 13) : ∀ n : Fin 241, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 240) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 240)
  all_goals revert i; decide +kernel

private def auxTable : Fin 13 → List ℤ :=
  ![[0, 829440, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 829440, 0, 0, -3317760, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -829440],
  [0, 829440, 0, 0, -829440, 0, 0, 0, 0, 0],
  [0, 0, 1658880, 0, 0, -2488320, 0, 0, 0, 0],
  [0, 0, 0, 829440, 0, 0, -829440, 0, 0, -829440],
  [0, 0, 0, 0, 0, 0, 0, 829440, 0, 0],
  [0, 0, 829440, 0, 0, -829440, 0, 0, -829440, 0],
  [0, 0, 0, -829440, 0, 0, 0, 0, 0, 0],
  [0, 829440, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 829440, 0, 0, -1658880, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -829440, 0, 0, 0, 0],
  [0, 829440, 0, 0, 0, 0, 0, -829440, 0, 0]]

private def aux (i : Fin 13) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 13) :
    ∀ n : Fin 10, jet (dilate e 29) (w i) n = aux i n := by
  apply verify (k := 10) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 29) (w i) (aux i)
    (series radius 9) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 9)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 13) (n : Fin 49) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 29) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 29) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 13) :
    ∀ n : Fin 49, jet (dilate e 5) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 49) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 5) (w i)
    (fun n => ∑ j, D j i * q j n) (series radius 48)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 48)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Five.Level72A
