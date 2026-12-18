import SectionEightThree26

/-! # Verify the coefficients and both operator matrices at level 26, subgroup 0x2000002 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Three.Level26
open Mixed

private theorem expansionBlock (r : Fin 32) : ∀ i (n : Fin 127), n.val / 4 = r.val →
    jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded (i : Fin 10) (n : Fin 127) : jet e (w i) n = q i n :=
  expansionBlock ⟨n.val / 4, by omega⟩ i n rfl

private theorem heckeBlock (r : Fin 5) : ∀ (i : Fin 10) (n : Fin 43), n.val / 10 = r.val →
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 9) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n := by
  fin_cases r <;> decide +kernel

theorem heckeChecked (i : Fin 10) (n : Fin 43) :
    q i (3 * n.val) + (if 3 ∣ n.val then 3 * jet (dilate e 9) (w i) (n.val / 3) else 0) =
      ∑ j, A j i * q j n :=
  heckeBlock ⟨n.val / 10, by omega⟩ i n rfl

private theorem diamondBlock (r : Fin 8) : ∀ (i : Fin 10) (n : Fin 43), n.val / 6 = r.val →
    jet (dilate e 3) (w i) n = ∑ j, D j i * q j n := by
  fin_cases r <;> decide +kernel

theorem diamondChecked (i : Fin 10) (n : Fin 43) :
    jet (dilate e 3) (w i) n = ∑ j, D j i * q j n :=
  diamondBlock ⟨n.val / 6, by omega⟩ i n rfl

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Three.Level26
