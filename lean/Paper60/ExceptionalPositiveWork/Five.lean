import Paper60.Gamma0ThirtySevenExceptional
import Paper60.Level63Elkies
import Paper60.Level63ExactOrder
import Paper60.Exceptional37Work.Intermediate
import Paper60.ExceptionalLevels
import Paper60.MainStatement
import Paper60.Exceptional108Work.At108

/-! **Existence direction of Theorem 1.1 for the five exceptional pairs.**

All five cases are proved: `X₀(37)`, `X_Δ₃₇(37)`, `X₀(63)`, `X_Δ₆₃(63)`, `X₀(108)`
(the last from `At108`). `exists_nonmodular_of_isExceptionalLevel_of_108` keeps `h108` as a
hypothesis; the unconditional theorem is `exists_nonmodular_of_isExceptionalLevel`. -/

namespace Paper60

open Analytic

/-- `X_Δ₆₃(63)` has 96 automorphisms and only 48 modular ones, so a non-modular one exists. -/
theorem exists_nonmodular_delta63 :
    ∃ u : Analytic.Aut (gammaDelta 63 delta63), ¬ Analytic.IsModular u := by
  obtain ⟨-, h96, h48⟩ := Level63.analytic_level63Conclusion
  by_contra hall
  simp only [not_exists, not_not] at hall
  have e : Nat.card {u : Analytic.Aut (gammaDelta 63 delta63) // Analytic.IsModular u} =
      Nat.card (Analytic.Aut (gammaDelta 63 delta63)) :=
    Nat.card_congr ((Equiv.subtypeEquivRight (fun u => ⟨fun _ => trivial, fun _ => hall u⟩)).trans
      (Equiv.Set.univ _))
  rw [h48, h96] at e
  omega

/-- The existence direction, with the `X₀(108)` case as the only hypothesis. -/
theorem exists_nonmodular_of_isExceptionalLevel_of_108
    (h108 : ∃ u : Analytic.Aut (gammaDelta 108 ⊤), ¬ Analytic.IsModular u) :
    ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), IsExceptionalLevel N Δ →
      ∃ u : Analytic.Aut (gammaDelta N Δ), ¬ Analytic.IsModular u := by
  intro N _ Δ h
  rcases isExceptionalLevel_iff.mp h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ <;> cases h
  · exact exists_nonmodular_gamma0_37
  · exact exists_nonmodular_gamma0_63
  · exact h108
  · exact exists_nonmodular_delta37
  · exact exists_nonmodular_delta63

/-- **Existence direction of Theorem 1.1**: every exceptional pair has a non-modular
automorphism. -/
theorem exists_nonmodular_of_isExceptionalLevel :
    ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), IsExceptionalLevel N Δ →
      ∃ u : Analytic.Aut (gammaDelta N Δ), ¬ Analytic.IsModular u :=
  exists_nonmodular_of_isExceptionalLevel_of_108 exists_nonmodular_gamma0_108

#print axioms exists_nonmodular_delta63
#print axioms exists_nonmodular_of_isExceptionalLevel_of_108
#print axioms exists_nonmodular_of_isExceptionalLevel

end Paper60
