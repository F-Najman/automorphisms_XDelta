import SectionEightFive84C
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 84, subgroup 0x8800808008a2002020022 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level84C
open Mixed Three Packed

private def radius : ℤ := 2^80

private theorem digits : ∀ (i : ZMod 84) (n : Fin 321), |fourier i n| ≤ 65536 :=
  Five.digits (by decide)

theorem expanded (i : Fin 7) : ∀ n : Fin 321, jet e (w i) n = q i n := by
  apply verify (R := radius) (W := 2^30) (Q := 2^50) e (w i) (q i)
    (series radius 320) (by decide) (by decide) (by decide) digits
    _ _ (by decide) (series_eq radius 320)
  all_goals revert i; decide +kernel

private def auxTable : Fin 7 → List ℤ :=
  ![[0, 596937600, 0, 0, 0, 0, 0, 0, 955100160, -459768960, -3885880320, 1193875200, 1975680000],
  [0, -420537600, 282240, 0, 0, 0, 0, 0, -673142400, 324011520, 2738292480, -841075200, -1392572160],
  [0, -591857280, 0, 282240, 0, 0, 0, 0, -946068480, 455817600, 3850318080, -1182585600, -1958181120],
  [0, -11289600, 0, 0, 282240, 0, 0, 0, -18063360, 8749440, 73382400, -22579200, -37255680],
  [0, -200672640, 0, 0, 0, 282240, 0, 0, -320624640, 154667520, 1305360000, -400780800, -664110720],
  [0, -447350400, 0, 0, 0, 0, 282240, 0, -715760640, 344615040, 2912152320, -894700800, -1480913280],
  [0, -110355840, 0, 0, 0, 0, 0, 282240, -176117760, 84672000, 717454080, -220147200, -365218560]]

private def aux (i : Fin 7) (n : ℕ) : ℤ := (auxTable i).getD n 0

private theorem inverseSeries (i : Fin 7) :
    ∀ n : Fin 13, jet (dilate e 17) (w i) n = aux i n := by
  apply verify (k := 13) (R := radius) (B := 65536) (W := 2^30) (Q := 2^50)
    (dilate e 17) (w i) (aux i)
    (series radius 12) (by decide) (by decide) (by decide)
    (fun j n => digits j ⟨n, by omega⟩) _ _ (by decide) (series_eq radius 12)
  all_goals revert i; decide +kernel

private theorem act : ∀ i (n : Fin 65),
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * aux i (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

theorem heckeChecked (i : Fin 7) (n : Fin 65) :
    q i (5 * n.val) + (if 5 ∣ n.val then 5 * jet (dilate e 17) (w i) (n.val / 5) else 0) =
      ∑ j, A j i * q j n := by
  have h : jet (dilate e 17) (w i) (n.val / 5) = aux i (n.val / 5) :=
    inverseSeries i ⟨n.val / 5, by omega⟩
  rw [h, act]

theorem diamondChecked (i : Fin 7) :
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

end Paper60.OggPort.Scan.Five.Level84C
