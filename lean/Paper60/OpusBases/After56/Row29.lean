import Paper60.OpusFour.Row29.Cover
import Paper60.X0Batch.Starter

/-! # Table 1, row 29, over the base X₀(60)

`OpusFour.Row29.row29_of_commute` needs every automorphism of X₀(60) to be modular. Here this
hypothesis is taken from `X0Batch.Full 60 7 24`, the open §8(a) statement at level 60 (see
`After56.Reduce.full60_of_lt`). Once `Full 60 7 24` is proved, `table1_row29_of_full60` leaves only
centrality of the deck involution `⟨13⟩`, which the FLT companion proves
(`table1_row29_central`). The upstairs order 16 comes from the modular count of the cover, not
from the base. -/

namespace Paper60.OpusBases.After56
open Paper60.Analytic Paper60.OpusFour.Row29

/-- **Table 1, row 29, conditional on `Full 60 7 24` and centrality of `⟨13⟩`.** -/
theorem table1_row29_of_full60 (h60 : X0Batch.Full 60 7 24)
    (hcomm : ∀ u : Aut (gammaDelta 60 Da), Commute u deck13) :
    Analytic.genus (gammaDelta 60 Da) = 15 ∧ Nat.card (Aut (gammaDelta 60 Da)) = 16 ∧
      ∀ u : Aut (gammaDelta 60 Da), IsModular u :=
  row29_of_commute h60.2.2 hcomm

end Paper60.OpusBases.After56

#print axioms Paper60.OpusBases.After56.table1_row29_of_full60
