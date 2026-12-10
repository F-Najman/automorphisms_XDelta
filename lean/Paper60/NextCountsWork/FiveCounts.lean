import Paper60.NextCountsWork.Cover37
import Paper60.ExceptionalPositiveWork.IndexTwo
import Paper60.ExceptionalPositiveWork.NonmodularCounts

/-! # Endpoints for the five exceptional rows

The order-120 case of `X_Δ₃₇(37)` is excluded unconditionally by `card_delta37_aut`
(`#Aut = 12`, `Cover37`). This discharges both conditional wrappers of
`ExceptionalPositiveWork`:

* `nonmodular_counts_37_108`: non-modular counts `2`, `6`, `108` for `X₀(37)`, `X_Δ₃₇(37)`,
  `X₀(108)`.
* `exceptional_modular_index_two`: `#Aut = 2 · #modular` for all five exceptional pairs. -/

namespace Paper60

theorem card_delta37_aut_ne_120 :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120 := by
  rw [card_delta37_aut]; decide

theorem nonmodular_counts_37_108 :
    Nat.card {u : Analytic.Aut (gammaDelta 37 ⊤) // ¬ Analytic.IsModular u} = 2 ∧
    Nat.card {u : Analytic.Aut (gammaDelta 37 delta37) // ¬ Analytic.IsModular u} = 6 ∧
    Nat.card {u : Analytic.Aut (gammaDelta 108 ⊤) // ¬ Analytic.IsModular u} = 108 :=
  nonmodular_counts_37_108_of_ne_120 card_delta37_aut_ne_120

theorem exceptional_modular_index_two :
    ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), IsExceptionalLevel N Δ →
      Nat.card (Analytic.Aut (gammaDelta N Δ)) =
        2 * Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} :=
  exceptional_modular_index_two_of_ne_120 card_delta37_aut_ne_120

#print axioms card_delta37_aut_ne_120
#print axioms nonmodular_counts_37_108
#print axioms exceptional_modular_index_two

end Paper60
