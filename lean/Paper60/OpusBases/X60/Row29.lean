import Paper60.OpusBases.X60.Classification
import Paper60.OpusBases.After56.Row29

/-! # Table 1, row 29, from the full automorphism group of X₀(60)

With `X60.full60` the only remaining hypothesis of `After56.table1_row29_of_full60` is the centrality
of the deck involution `⟨13⟩`; the FLT companion proves it (`Paper60.table1_row29_central`). -/

namespace Paper60.OpusBases.X60
open Paper60.Analytic Paper60.OpusFour.Row29

/-- **Table 1, row 29, conditional only on centrality of `⟨13⟩`.** -/
theorem table1_row29 (hcomm : ∀ u : Aut (gammaDelta 60 Da), Commute u deck13) :
    Analytic.genus (gammaDelta 60 Da) = 15 ∧ Nat.card (Aut (gammaDelta 60 Da)) = 16 ∧
      ∀ u : Aut (gammaDelta 60 Da), IsModular u :=
  After56.table1_row29_of_full60 full60 hcomm

end Paper60.OpusBases.X60

#print axioms Paper60.OpusBases.X60.table1_row29
