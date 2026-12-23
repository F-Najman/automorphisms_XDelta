import SectionEightFive108A
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 108, subgroup 0x8000a00028000a00028000a0002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level108A
open Mixed Three Packed

private def radius : ℤ := 2^96

private theorem digits : ∀ (i : ZMod 108) (n : Fin 541), |fourier i n| ≤ 262144 :=
  Five.digits_le (D := 262144) (by decide)

theorem expanded (i : Fin 5) : ∀ n : Fin 541, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 540) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 540)
  all_goals revert i; decide +kernel

private def auxTable : Fin 5 → List ℤ :=
  ![[0, 0, 0, -93312, 0, -279936, 0, -186624, 0, 93312, 0, 559872, 0, -373248, 0, 0, 0, -559872, 0, 559872, 0, -93312],
  [0, 93312, 93312, 93312, 0, 279936, 0, 93312, 93312, -93312, 0, -559872, 0, 0, -93312, 0, 0, 559872, 0, -373248, -279936, 93312],
  [0, -93312, 0, 0, 0, 559872, 0, 186624, 0, -186624, 0, -559872, 0, 279936, 0, 279936, 0, 0, 0, -186624, 0, 93312],
  [0, -93312, 0, -93312, 93312, -279936, 0, -93312, 0, 93312, -279936, 559872, 0, 0, 0, 0, 93312, -559872, 0, 373248, 0, -93312],
  [0, -93312, 0, -93312, 0, 0, 0, -93312, 0, 93312, 0, 279936, 0, 0, 0, 0, 0, -559872, 0, 373248, 0, -93312]]

private def aux (i : Fin 5) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 5) :
    ∀ n : Fin 22, jet (dilate e 65) (w i) n = aux i n := by
  apply verify (k := 22) (R := radius) (B := 262144) (W := 2^30) (Q := 2^50)
    (dilate e 65) (w i) (aux i)
    (series radius 21) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 21)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 109),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 5) (n : Fin 109) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 65) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 65) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 5) :
    ∀ n : Fin 109, jet (dilate e 5) (w i) n = ∑ j, D j i * q j n := by
  apply verify (k := 109) (R := radius) (B := 262144) (W := 2^30) (Q := 2^50)
    (dilate e 5) (w i)
    (fun n => ∑ j, D j i * q j n) (series radius 108)
    (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 108)
  all_goals revert i; decide +kernel

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Five.Level108A
