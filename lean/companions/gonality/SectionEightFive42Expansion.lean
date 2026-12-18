import SectionEightFive42
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 42, subgroup 0x20020002002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level42
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 42) (n : Fin 241), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 13) : ∀ n : Fin 241, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 240) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 240)
  all_goals revert i; decide +kernel

private def auxTable : Fin 13 → List ℤ :=
  ![[0, -6604416, 4402944, 11007360, -2201472, -4402944, 2201472, 1100736, 8805888, -7705152],
  [0, -4402944, 2201472, 8805888, 0, -4402944, 1100736, 2201472, 6604416, -8805888],
  [0, -8805888, 5503680, 9906624, -5503680, 0, 2201472, 2201472, 7705152, -4402944],
  [0, -4402944, 2201472, 6604416, -1100736, -2201472, 1100736, 2201472, 5503680, -5503680],
  [0, -2201472, 1100736, 5503680, 0, -3302208, 1100736, 0, 4402944, -5503680],
  [0, -4402944, 3302208, 4402944, -2201472, 0, 1100736, 2201472, 2201472, -2201472],
  [0, -3302208, 2201472, 4402944, -2201472, 0, 1100736, 0, 3302208, -2201472],
  [0, 0, 0, 2201472, 1100736, -2201472, 0, 0, 1100736, -3302208],
  [0, -2201472, 1100736, 2201472, -1100736, 0, 1100736, 0, 2201472, 0],
  [0, -2201472, 1100736, 2201472, -1100736, 0, 0, 1100736, 2201472, -1100736],
  [0, 0, 0, 1100736, 0, -1100736, 0, 0, 1100736, -1100736],
  [0, 0, 0, 0, 1100736, 0, 0, 0, -1100736, 0],
  [0, -1100736, 1100736, 1100736, -1100736, 0, 0, 0, 1100736, 0]]

private def aux (i : Fin 13) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 13) :
    ∀ n : Fin 10, jet (dilate e 17) (w i) n = aux i n := by
  apply verify (k := 10) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 17) (w i) (aux i)
    (series radius 9) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 9)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 49),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 13) (n : Fin 49) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 17) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 17) (w i) (n.val / 5) = aux i (n.val / 5) :=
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

end Paper60.OggPort.Scan.Five.Level42
