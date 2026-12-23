import SectionEightEisen63C

/-! # Hecke and inverse diamond identities through degree 48 for the 13 level-63 combinations in family C -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen.Level63C
open Paper60.OggPort.Scan.Mixed63

private theorem heckeBlock (r : Fin 5) : ∀ (i : Fin 13) (n : Fin 49), n.val / 10 = r.val →
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n := by
  fin_cases r <;> decide +kernel

theorem heckeChecked (i : Fin 13) (n : Fin 49) :
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n :=
  heckeBlock ⟨n.val / 10, by omega⟩ i n rfl

private theorem diamondBlock (r : Fin 10) : ∀ (i : Fin 13) (n : Fin 49), n.val / 5 = r.val →
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n := by
  fin_cases r <;> decide +kernel

theorem diamondChecked (i : Fin 13) (n : Fin 49) :
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n :=
  diamondBlock ⟨n.val / 5, by omega⟩ i n rfl

#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Eisen.Level63C
