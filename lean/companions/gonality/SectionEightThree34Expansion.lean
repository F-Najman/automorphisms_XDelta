import SectionEightThree34

/-! # Verify the coefficients and both operator matrices at level 34, subgroup 0x20228a202 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Three.Level34
open Mixed

private theorem expansionBlock (r : Fin 14) : ∀ i (n : Fin 55), n.val / 4 = r.val →
    jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded (i : Fin 5) (n : Fin 55) : jet e (w i) n = q i n :=
  expansionBlock ⟨n.val / 4, by omega⟩ i n rfl

private theorem heckeBlock (r : Fin 2) : ∀ (i : Fin 5) (n : Fin 19), n.val / 10 = r.val →
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 23) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  fin_cases r <;> decide +kernel

theorem heckeChecked (i : Fin 5) (n : Fin 19) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 23) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n :=
  heckeBlock ⟨n.val / 10, by omega⟩ i n rfl

private theorem diamondBlock (r : Fin 4) : ∀ (i : Fin 5) (n : Fin 19), n.val / 6 = r.val →
    jet (dilate e 3) (w i) n = ∑ j, D j i * q j n := by
  fin_cases r <;> decide +kernel

theorem diamondChecked (i : Fin 5) (n : Fin 19) :
    jet (dilate e 3) (w i) n = ∑ j, D j i * q j n :=
  diamondBlock ⟨n.val / 6, by omega⟩ i n rfl

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Three.Level34
