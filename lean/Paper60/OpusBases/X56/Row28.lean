import Paper60.OpusBases.X56.Classification
import Paper60.OpusFour.Row28.Cover

/-! # Table 1, row 28, over the base X₀(56)

`row28_of_commute` needed every automorphism of X₀(56) to be modular. `X56.all_modular`
supplies this, so only centrality of the deck involution `⟨5⟩` remains. The FLT companion
proves centrality in `table1_row28_central` (`CheckOpusFourHecke`). -/

namespace Paper60.OpusBases.X56
open Paper60.Analytic Paper60.OpusFour.Row28

/-- **Table 1, row 28, conditional only on centrality of the deck involution.** -/
theorem table1_row28_of_commute
    (hcomm : ∀ u : Aut (gammaDelta 56 Da), Commute u deck5) :
    Analytic.genus (gammaDelta 56 Da) = 9 ∧ Nat.card (Aut (gammaDelta 56 Da)) = 32 ∧
      ∀ u : Aut (gammaDelta 56 Da), IsModular u :=
  row28_of_commute all_modular hcomm

end Paper60.OpusBases.X56

#print axioms Paper60.OpusBases.X56.table1_row28_of_commute
