import Paper60.OpusBases.After56.W26Full
import Paper60.OpusFour.UnramifiedDecks

/-! # Table 1, row 5, over the base X₀(26)

`OpusFour.UnramifiedDecks.row5_of_normal` took two hypotheses: normality of the deck group of the
unramified triple cover `X_Δ(26) → X₀(26)` and the modularity of every automorphism of X₀(26).
`W26.X0_26_full_aut` supplies the second, so only normality of the deck group remains. -/

namespace Paper60.OpusBases.After56
open Paper60.Analytic Paper60.OpusFour Paper60.OpusFour.Table1Mask Paper60.SectionEight
open Paper60.OpusFour.UnramifiedDecks

/-- **Table 1, row 5, conditional only on normality of the deck group.** -/
theorem table1_row5_of_normal
    (hnorm : ∀ u : Aut T1Row5.H, u ∈ DiamondDeck.norm T1Row5.Da_le_top) :
    Nat.card (Aut T1Row5.H) = 12 ∧ ∀ u : Aut T1Row5.H, IsModular u :=
  row5_of_normal hnorm W26.X0_26_full_aut.2.2

end Paper60.OpusBases.After56

#print axioms Paper60.OpusBases.After56.table1_row5_of_normal
