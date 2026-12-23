import SectionEightInert72I
import SectionEightInertSeries

/-! # Packed coefficient and operator checks at level 72, subgroup 0x800002800002800002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65000

namespace Paper60.OggPort.Scan.Inert.Level72I
open Mixed Three Five Packed

private def radius : ℤ := 2^96

private theorem digits : ∀ (i : ZMod 72) (n : Fin 2209), |fourier i n| ≤ 524288 :=
  Five.digits_le (D := 524288) (by decide)

theorem expanded (i : Fin 8) : ∀ n : Fin 2209, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fast radius 2208) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fast_eq radius 2208 (by decide))
  all_goals revert i; decide +kernel

private def auxTable : Fin 8 → List ℤ :=
  ![[0, 414720, 0, 0, 0],
  [0, 0, 414720, 0, 0],
  [0, 0, 0, 414720, 0],
  [0, 0, 0, 0, 829440],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, -414720],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, -414720]]

private def aux (i : Fin 8) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 8) :
    ∀ n : Fin 5, jet (dilate e 47) (w i) n = aux i n := by
  apply verify (k := 5) (R := radius) (B := 524288) (W := 2^30) (Q := 2^50)
    (dilate e 47) (w i) (aux i)
    (fast radius 4) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fast_eq radius 4 (by decide))
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 97),
    q i (23 * n.val) + (if 23 ∣ n.val then 23 * aux i (n.val / 23) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 8) (n : Fin 97) :
    q i (23 * n.val) + (if 23 ∣ n.val then 23 * jet (dilate e 47) (w i) (n.val / 23) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 47) (w i) (n.val / 23) = aux i (n.val / 23) :=
    inverseSeries i ⟨n.val / 23, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 8) :
    ∀ n : Fin 97, jet (dilate e 23) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 97) (R := radius) (B := 524288) (W := 2^30) (Q := 2^50)
    (dilate e 23) (w i)
    (fun n => ∑ j, D j i * q j n) (fast radius 96)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fast_eq radius 96 (by decide))
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Inert.Level72I
