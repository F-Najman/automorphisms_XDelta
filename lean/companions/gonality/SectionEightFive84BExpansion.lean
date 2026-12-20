import SectionEightFive84B
import SectionEightFiveSeries

/-! # Packed coefficient and operator checks at level 84, subgroup 0x802802800802002802802 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Five.Level84B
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
  ![[0, -373629312, 0, -1017531648, 0, 4070126592, 0, -1017531648, 722534400, 1789232256, -313399296, 2036305152, -2123009280],
  [0, 343542528, -56448, 935682048, 0, -3742728192, 0, 935682048, -664336512, -1645289856, 288223488, -1872493056, 1952197632],
  [0, 19135872, 0, 52327296, 0, -209534976, 0, 52383744, -37199232, -92123136, 16369920, -104711040, 109170432],
  [0, 345969792, 0, 942117120, -56448, -3768468480, 0, 942117120, -668965248, -1656579456, 290142720, -1885419648, 1965632256],
  [0, 178714368, 0, 486807552, 0, -1947286656, 0, 486807552, -345687552, -855977472, 149982336, -974179584, 1015668864],
  [0, 59326848, 0, 161441280, 0, -645765120, -56448, 161441280, -114532992, -283820544, 49674240, -323164800, 336825216],
  [0, 322035840, 0, 877427712, 0, -3509710848, 0, 877371264, -623016576, -1542610944, 270160128, -1755815040, 1830495744]]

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

end Paper60.OggPort.Scan.Five.Level84B
