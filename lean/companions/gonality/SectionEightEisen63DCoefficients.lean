import SectionEightEisen63D

/-! # Fourier coefficients through degree 96 for the 17 level-63 combinations in family D -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen.Level63D
open Paper60.OggPort.Scan.Mixed63

/-- Smaller blocks at higher degrees keep the convolution checks bounded. -/
private theorem low (r : Fin 5) : ∀ i (n : Fin 97), n.val / 5 = r.val →
    jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

private theorem middle (r : Fin 9) : ∀ i (n : Fin 97), 24 ≤ n.val →
    (n.val - 24) / 3 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

private theorem high (r : Fin 24) : ∀ i (n : Fin 97), 49 ≤ n.val →
    (n.val - 49) / 2 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded (i : Fin 17) (n : Fin 97) : jet e (w i) n = q i n := by
  by_cases lo : n.val < 24
  · exact low ⟨n.val / 5, by omega⟩ i n rfl
  by_cases mid : n.val < 49
  · exact middle ⟨(n.val - 24) / 3, by omega⟩ i n (by omega) rfl
  exact high ⟨(n.val - 49) / 2, by omega⟩ i n (by omega) rfl

#print axioms expanded

end Paper60.OggPort.Scan.Eisen.Level63D
