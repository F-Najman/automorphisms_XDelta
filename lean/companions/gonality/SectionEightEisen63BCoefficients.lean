import SectionEightEisen63B

/-! # Fourier coefficients through degree 96 for the twelve level-63 combinations in family B -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen.Level63B
open Arithmetic63

/-- Smaller blocks at higher degrees keep the convolution checks bounded. -/
private theorem low (r : Fin 3) : ∀ i (n : Fin 97), n.val / 8 = r.val →
    jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

private theorem middle (r : Fin 5) : ∀ i (n : Fin 97), 24 ≤ n.val →
    (n.val - 24) / 5 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

private theorem high (r : Fin 16) : ∀ i (n : Fin 97), 49 ≤ n.val →
    (n.val - 49) / 3 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded (i : Fin 12) (n : Fin 97) : jet e (w i) n = q i n := by
  by_cases lo : n.val < 24
  · exact low ⟨n.val / 8, by omega⟩ i n rfl
  by_cases mid : n.val < 49
  · exact middle ⟨(n.val - 24) / 5, by omega⟩ i n (by omega) rfl
  exact high ⟨(n.val - 49) / 3, by omega⟩ i n (by omega) rfl

#print axioms expanded

end Paper60.OggPort.Scan.Eisen.Level63B
