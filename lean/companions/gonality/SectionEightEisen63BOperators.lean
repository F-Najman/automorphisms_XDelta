import SectionEightEisen63B

/-! # Hecke and inverse diamond identities through degree 48 for the twelve level-63 combinations in family B -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen.Level63B
open Arithmetic63

private theorem heckeBlock (r : Fin 3) : ∀ (i : Fin 12) (n : Fin 49), n.val / 17 = r.val →
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n := by
  fin_cases r <;> decide +kernel

theorem heckeChecked (i : Fin 12) (n : Fin 49) :
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n :=
  heckeBlock ⟨n.val / 17, by omega⟩ i n rfl

private theorem diamondBlock (r : Fin 7) : ∀ (i : Fin 12) (n : Fin 49), n.val / 7 = r.val →
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n := by
  fin_cases r <;> decide +kernel

theorem diamondChecked (i : Fin 12) (n : Fin 49) :
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n :=
  diamondBlock ⟨n.val / 7, by omega⟩ i n rfl

#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Eisen.Level63B
