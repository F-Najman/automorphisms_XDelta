import SectionEightSeven60A
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 60, subgroup 0x802802000802802 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Seven.Level60A
open Mixed Three Five Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 60) (n : Fin 337), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 15) : ∀ n : Fin 337, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 336) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 336)
  all_goals revert i; decide +kernel

private def auxTable : Fin 15 → List ℤ :=
  ![[0, 0, -1382400, 0, 691200, -1382400, 1036800],
  [0, 1728000, -345600, 1036800, -2419200, -1728000, 1728000],
  [0, 345600, 345600, 0, -691200, 0, 0],
  [0, -345600, 0, -345600, 691200, 345600, -345600],
  [0, -345600, -345600, -345600, 691200, 345600, -345600],
  [0, 0, 345600, 345600, -345600, 345600, -345600],
  [0, 345600, 0, 0, -345600, -345600, 345600],
  [0, 345600, -345600, 0, -345600, -345600, 345600],
  [0, 345600, 0, 0, -345600, -345600, 345600],
  [0, -1036800, 345600, -691200, 1382400, 1382400, -1728000],
  [0, -1036800, 0, -345600, 1382400, 691200, -691200],
  [0, -691200, 345600, -345600, 691200, 691200, -691200],
  [0, -691200, 691200, -691200, 1036800, 1382400, -1382400],
  [0, -691200, 0, -345600, 1036800, 691200, -691200],
  [0, -345600, 345600, -345600, 0, 691200, -691200]]

private def aux (i : Fin 15) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 15) :
    ∀ n : Fin 7, jet (dilate e 43) (w i) n = aux i n := by
  apply verify (k := 7) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 43) (w i) (aux i)
    (series radius 6) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 6)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (7 * n.val) + (if 7 ∣ n.val then 7 * aux i (n.val / 7) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 15) (n : Fin 49) :
    q i (7 * n.val) + (if 7 ∣ n.val then 7 * jet (dilate e 43) (w i) (n.val / 7) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 43) (w i) (n.val / 7) = aux i (n.val / 7) :=
    inverseSeries i ⟨n.val / 7, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 15) :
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

end Paper60.OggPort.Scan.Seven.Level60A
