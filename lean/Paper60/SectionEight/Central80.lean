import Paper60.SectionEight.Central48Classification

/-! # The previous order exclusions for X₁(24)

The genus-five arguments are in `Central48Bounds`. Keep the original
level-specific statements available as consequences of the exact count.
-/

namespace Paper60.SectionEight.Central80

open Paper60.Analytic
open NormalizerLean (pmOne)

local notation "G" => Aut (gammaDelta 24 (pmOne 24))

theorem card_aut_ne_80 : Nat.card G ≠ 80 := by
  rw [Central48.classification_24.1]
  decide

theorem card_aut_ne_144 : Nat.card G ≠ 144 := by
  rw [Central48.classification_24.1]
  decide

theorem card_aut_ne_336 : Nat.card G ≠ 336 := by
  rw [Central48.classification_24.1]
  decide

theorem card_aut_mem : Nat.card G ∈ ({16, 48} : Finset ℕ) := by
  rw [Central48.classification_24.1]
  decide

end Paper60.SectionEight.Central80
