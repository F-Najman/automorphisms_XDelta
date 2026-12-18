import SectionEightMixed45

/-! # Verify the coefficients and both operator matrices at level 45, subgroup 0x1020140a0102 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Mixed.Level45

private theorem expansionBlock (r : Fin 19) : ∀ i (n : Fin 73), n.val / 4 = r.val →
    jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded (i : Fin 11) (n : Fin 73) : jet e (w i) n = q i n :=
  expansionBlock ⟨n.val / 4, by omega⟩ i n rfl

private theorem heckeBlock (r : Fin 4) : ∀ (i : Fin 11) (n : Fin 37), n.val / 10 = r.val →
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 23) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n := by
  fin_cases r <;> decide +kernel

theorem heckeChecked (i : Fin 11) (n : Fin 37) :
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 23) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n :=
  heckeBlock ⟨n.val / 10, by omega⟩ i n rfl

private theorem diamondBlock (r : Fin 7) : ∀ (i : Fin 11) (n : Fin 37), n.val / 6 = r.val →
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n := by
  fin_cases r <;> decide +kernel

theorem diamondChecked (i : Fin 11) (n : Fin 37) :
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n :=
  diamondBlock ⟨n.val / 6, by omega⟩ i n rfl

#print axioms expanded
#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Mixed.Level45
