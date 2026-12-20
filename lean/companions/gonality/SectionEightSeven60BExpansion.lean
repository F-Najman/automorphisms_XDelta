import SectionEightSeven60B
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 60, subgroup 0x8020200a0080802 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Seven.Level60B
open Mixed Three Five Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 60) (n : Fin 337), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 13) : ∀ n : Fin 337, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 336) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 336)
  all_goals revert i; decide +kernel

private def auxTable : Fin 13 → List ℤ :=
  ![[0, -1728000, 0, -2592000, 0, -3456000, 0],
  [0, 0, 864000, 0, -864000, 0, 864000],
  [0, 0, 0, -864000, 0, -3456000, 0],
  [0, 0, 0, 0, 0, 0, 864000],
  [0, 0, 0, -1728000, 0, -2592000, 0],
  [0, 0, 864000, 0, 864000, 0, 0],
  [0, 0, 0, -864000, 0, -1728000, 0],
  [0, 0, 0, 0, -864000, 0, 864000],
  [0, -864000, 0, -864000, 0, -1728000, 0],
  [0, 0, 864000, 0, 0, 0, 0],
  [0, -864000, 0, -864000, 0, -864000, 0],
  [0, 0, 0, 0, 0, -864000, 0],
  [0, -864000, 0, 0, 0, 0, 0]]

private def aux (i : Fin 13) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 13) :
    ∀ n : Fin 7, jet (dilate e 43) (w i) n = aux i n := by
  apply verify (k := 7) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 43) (w i) (aux i)
    (series radius 6) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 6)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (7 * n.val) + (if 7 ∣ n.val then 7 * aux i (n.val / 7) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 13) (n : Fin 49) :
    q i (7 * n.val) + (if 7 ∣ n.val then 7 * jet (dilate e 43) (w i) (n.val / 7) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 43) (w i) (n.val / 7) = aux i (n.val / 7) :=
    inverseSeries i ⟨n.val / 7, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 13) :
    ∀ n : Fin 49, jet (dilate e 7) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 49) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 7) (w i)
    (fun n => ∑ j, D j i * q j n) (series radius 48)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 48)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Seven.Level60B
