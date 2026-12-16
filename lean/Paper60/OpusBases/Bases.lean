import Paper60.OpusBases.Curve40
import Paper60.OpusBases.L28Full
import Paper60.OpusFour.Row15.Cover
import Paper60.OpusFour.TripleCovers

/-! # Table 1 reductions with the base hypotheses discharged

The new base theorems remove the `hbase` hypotheses of existing main-side reductions:

* row 15 (`X_Δ(40)` over `X₀(40)`): `table1_row15_of_commute` needs only that every automorphism
  commutes with the deck involution `⟨7⟩` (proved in the FLT companion as
  `Paper60.table1_row15_central`; there `table1_row15_genus_full_aut_of_base X0_40_all_modular`
  gives the full order directly);
* row 6 (`X_Δ(28)` over `X₀(28)`, an unramified triple cover): `table1_row6_of_normal` needs only
  normality of the deck group.

Row 7 (base `X₀(28)`) also takes `L28.X0_28_full_aut.2.2` as its `hbase`; its remaining inputs are
the two cusp tests of `companions/ogg-port/CheckOpusFourRemaining.lean`. -/

namespace Paper60.OpusBases.Bases

open Paper60.Analytic

/-- **Table 1, row 15, from centrality of the deck involution alone.** -/
theorem table1_row15_of_commute
    (hcomm : ∀ u : Aut (gammaDelta 40 OpusFour.Row15.Da), Commute u OpusFour.Row15.deck7) :
    Analytic.genus (gammaDelta 40 OpusFour.Row15.Da) = 7 ∧
      Nat.card (Aut (gammaDelta 40 OpusFour.Row15.Da)) = 8 ∧
      ∀ u : Aut (gammaDelta 40 OpusFour.Row15.Da), IsModular u :=
  OpusFour.Row15.row15_of_commute Level40.X0_40_all_modular hcomm

/-- **Table 1, row 6, from normality of the deck group alone.** -/
theorem table1_row6_of_normal
    (hnorm : ∀ u : Aut (gammaDelta 28 NearHurwitzWork.L28.D28),
      u ∈ SectionEight.DiamondDeck.norm (le_top : NearHurwitzWork.L28.D28 ≤ ⊤)) :
    Nat.card (Aut (gammaDelta 28 NearHurwitzWork.L28.D28)) = 36 ∧
      ∀ u : Aut (gammaDelta 28 NearHurwitzWork.L28.D28), IsModular u :=
  OpusFour.TripleCovers.row6_of_normal hnorm L28.X0_28_full_aut.2.2

end Paper60.OpusBases.Bases

#print axioms Paper60.OpusBases.Bases.table1_row15_of_commute
#print axioms Paper60.OpusBases.Bases.table1_row6_of_normal
