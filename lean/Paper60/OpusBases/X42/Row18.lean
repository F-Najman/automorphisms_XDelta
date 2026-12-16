import Paper60.OpusBases.X42.Classification
import Paper60.OpusFour.Row18.Cover

/-! # Table 1, row 18, over the base X₀(42)

`row18_of_commute` needed every automorphism of X₀(42) to be modular. `X42.all_modular`
supplies this, so only centrality of the deck involution `⟨11⟩` remains. The FLT companion
proves centrality in `table1_row18_central` (`CheckOpusFourHecke`). -/

namespace Paper60.OpusBases.X42
open Paper60.Analytic Paper60.OpusFour.Row18

/-- **Table 1, row 18, conditional only on centrality of the deck involution.** -/
theorem table1_row18_of_commute
    (hcomm : ∀ u : Aut (gammaDelta 42 Da), Commute u deck11) :
    Analytic.genus (gammaDelta 42 Da) = 9 ∧ Nat.card (Aut (gammaDelta 42 Da)) = 16 ∧
      ∀ u : Aut (gammaDelta 42 Da), IsModular u :=
  row18_of_commute all_modular hcomm

end Paper60.OpusBases.X42

#print axioms Paper60.OpusBases.X42.table1_row18_of_commute
