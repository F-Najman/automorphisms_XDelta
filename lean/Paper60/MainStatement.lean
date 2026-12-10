import Paper60.CompactCurve
import Paper60.Congruence
import Paper60.ExceptionalLevels

/-! The complex-analytic formulation of Theorem 1.1 of Hexagon 2611.00443v1.
The comparison with the modular curve over the algebraic closure of ℚ is a
separate obligation. These definitions are targets, not proofs. -/

namespace Paper60
open Analytic

/-- Both directions of the classification on the compact Riemann surface. -/
def AnalyticClassification : Prop :=
  ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), -1 ∈ Δ →
    2 ≤ genus (gammaDelta N Δ) →
    ((∃ u : Aut (gammaDelta N Δ), ¬ IsModular u) ↔ IsExceptionalLevel N Δ)

/-- The three further numerical conclusions in Theorem 1.1. -/
def Level63Conclusion : Prop :=
  let H := gammaDelta 63 delta63
  genus H = 9 ∧ Nat.card (Aut H) = 96 ∧ Nat.card {u : Aut H // IsModular u} = 48

def AnalyticTheorem11 : Prop := AnalyticClassification ∧ Level63Conclusion

end Paper60
