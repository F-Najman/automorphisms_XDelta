import Paper60.ExceptionalPositiveWork.NonmodularCounts
import Paper60.Level63Proposition91
import Paper60.Level63ExactOrder
import Paper60.ExceptionalLevels

/-! # Exceptional rows: `#Aut = 2 · #modular`

Proved unconditionally: `X₀(37)` (4 = 2·2), `X₀(63)` (48 = 2·24), `X_Δ₆₃(63)` (96 = 2·48),
`X₀(108)` (216 = 2·108).

`X_Δ₃₇(37)`: modular count 6 is proved and `#Aut ∈ {12, 120}` is proved; `#Aut = 12` needs the
single missing statement `Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120`.
`exceptional_modular_index_two_of_ne_120` is the full theorem under that hypothesis. -/

namespace Paper60

theorem index_two_gamma0_37 :
    Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) =
      2 * Nat.card {u : Analytic.Aut (gammaDelta 37 ⊤) // Analytic.IsModular u} := by
  rw [card_gamma0_37_aut, gamma0_37_modularAut_count]

theorem index_two_gamma0_108 :
    Nat.card (Analytic.Aut (gammaDelta 108 ⊤)) =
      2 * Nat.card {u : Analytic.Aut (gammaDelta 108 ⊤) // Analytic.IsModular u} := by
  rw [card_gamma0_108_aut, gamma0_108_modularAut_count]

theorem index_two_gamma0_63 :
    Nat.card (Analytic.Aut (gammaDelta 63 ⊤)) =
      2 * Nat.card {u : Analytic.Aut (gammaDelta 63 ⊤) // Analytic.IsModular u} := by
  have h := gamma0_63_modularAut_count
  have h2 := Level63.card_baseAut_eq_48
  have h3 : Nat.card (Analytic.Aut (gammaDelta 63 ⊤)) = 48 := by
    rw [gammaDelta_top]; exact h2
  rw [h, h3]

theorem index_two_delta63 :
    Nat.card (Analytic.Aut (gammaDelta 63 delta63)) =
      2 * Nat.card {u : Analytic.Aut (gammaDelta 63 delta63) // Analytic.IsModular u} := by
  obtain ⟨-, h96, h48⟩ := Level63.analytic_level63Conclusion
  rw [h96, h48]

theorem index_two_delta37_of_ne_120
    (h120 : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) =
      2 * Nat.card {u : Analytic.Aut (gammaDelta 37 delta37) // Analytic.IsModular u} := by
  rw [card_delta37_aut_of_ne_120 h120, Level37.modular_count]

theorem exceptional_modular_index_two_of_ne_120
    (h120 : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120) :
    ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), IsExceptionalLevel N Δ →
      Nat.card (Analytic.Aut (gammaDelta N Δ)) =
        2 * Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} := by
  intro N _ Δ h
  rcases isExceptionalLevel_iff.mp h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ <;> cases h
  · exact index_two_gamma0_37
  · exact index_two_gamma0_63
  · exact index_two_gamma0_108
  · exact index_two_delta37_of_ne_120 h120
  · exact index_two_delta63

#print axioms index_two_gamma0_37
#print axioms index_two_gamma0_63
#print axioms index_two_gamma0_108
#print axioms index_two_delta63
#print axioms exceptional_modular_index_two_of_ne_120

end Paper60
