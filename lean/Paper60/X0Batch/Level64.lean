import Paper60.X0Batch.Basic

/-! # The full automorphism group of `X₀(64)`

`X₀(64)` has genus three (`genus64`) and `96` modular automorphisms (`modular64`, `h = 8`).
Hurwitz gives at most `84 · 2 = 168 < 2 · 96` automorphisms. Since the modular subgroup has order
dividing the full order, the full order is `96` and every automorphism is modular. -/

namespace Paper60.X0Batch

/-- **`X₀(64)`: genus 3, exactly 96 automorphisms, all modular.** -/
theorem X0_64_full_aut : Full 64 3 96 :=
  full_of_le genus64 (by norm_num) modular64 (card_aut_le_hurwitz genus64 (by norm_num))
    (by norm_num)

end Paper60.X0Batch

#print axioms Paper60.X0Batch.X0_64_full_aut
