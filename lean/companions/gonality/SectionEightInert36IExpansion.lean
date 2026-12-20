import SectionEightInert36I
import SectionEightInertSeries

/-! # Packed coefficient and operator checks at level 36, subgroup 0x802802802 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65000

namespace Paper60.OggPort.Scan.Inert.Level36I
open Mixed Three Five Packed

private def radius : ℤ := 2^96

private theorem digits : ∀ (i : ZMod 36) (n : Fin 553), |fourier i n| ≤ 524288 :=
  Five.digits_le (D := 524288) (by decide)

theorem expanded (i : Fin 3) : ∀ n : Fin 553, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (fast radius 552) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (fast_eq radius 552 (by decide))
  all_goals revert i; decide +kernel

private def auxTable : Fin 3 → List ℤ :=
  ![[0, 5184],
  [0, 0],
  [0, 0]]

private def aux (i : Fin 3) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 3) :
    ∀ n : Fin 2, jet (dilate e 11) (w i) n = aux i n := by
  apply verify (k := 2) (R := radius) (B := 524288) (W := 2^30) (Q := 2^50)
    (dilate e 11) (w i) (aux i)
    (fast radius 1) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fast_eq radius 1 (by decide))
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 25),
    q i (23 * n.val) + (if 23 ∣ n.val then 23 * aux i (n.val / 23) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 3) (n : Fin 25) :
    q i (23 * n.val) + (if 23 ∣ n.val then 23 * jet (dilate e 11) (w i) (n.val / 23) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 11) (w i) (n.val / 23) = aux i (n.val / 23) :=
    inverseSeries i ⟨n.val / 23, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 3) :
    ∀ n : Fin 25, jet (dilate e 23) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 25) (R := radius) (B := 524288) (W := 2^30) (Q := 2^50)
    (dilate e 23) (w i)
    (fun n => ∑ j, D j i * q j n) (fast radius 24)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (fast_eq radius 24 (by decide))
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Inert.Level36I
