import Paper60.OpusFour.UnramifiedDecks
import Paper60.OpusFour.Table2Row2
import Paper60.OpusFour.Table2Row13
import Paper60.OpusFour.Table2Row17
import Paper60.OpusFour.Table2Row24
import Paper60.OpusFour.Table2Row5
import Paper60.OpusFour.Table2Row14
import Paper60.OpusFour.Table2Row15
import Paper60.OpusFour.Table2Row18
import Paper60.OpusFour.Table2Row19
import Paper60.OpusFour.Table2Row20
import Paper60.OpusFour.Table2Row26

/-! # Deck groups of the unramified Table 2 covers

For the Table 2 rows whose forgetful map `X_Δ(N) → X₀(N)` has ramification degree `0`
(`Table2RowI.cover`), `UnramifiedDecks.deck_of_unramified` gives a covering map whose deck group
has order the degree and consists of modular automorphisms:

| row | N | degree |
|---|---|---|
| 2 | 75 | 2 |
| 13 | 150 | 2 |
| 17 | 175 | 2 |
| 24 | 200 | 2 |
| 5 | 98 | 3 |
| 14 | 150 | 4 |
| 15 | 162 | 3 |
| 18 | 175 | 6 |
| 19 | 175 | 4 |
| 20 | 175 | 12 |
| 26 | 200 | 4 |

Row 9 (`X_Δ(125)`) is ramified at the elliptic points and is not included. -/

noncomputable section

namespace Paper60.OpusFour.Table2Decks

open TauCeti TauCeti.RiemannSurface Analytic ClaudeWork.DescentModular
open Paper60.SectionEight

/-- Table 2, row 2: an unramified covering of `X₀(75)` of degree 2; its deck group has order 2
and consists of modular automorphisms. -/
theorem row2_deck : IsCoveringMap (forget Table2Row2.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row2.Da_le_top) = 2 ∧
    ∀ x ∈ DiamondDeck.group Table2Row2.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row2.cover.1 Table2Row2.cover.2

/-- Table 2, row 13: an unramified covering of `X₀(150)` of degree 2; its deck group has order 2
and consists of modular automorphisms. -/
theorem row13_deck : IsCoveringMap (forget Table2Row13.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row13.Da_le_top) = 2 ∧
    ∀ x ∈ DiamondDeck.group Table2Row13.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row13.cover.1 Table2Row13.cover.2

/-- Table 2, row 17: an unramified covering of `X₀(175)` of degree 2; its deck group has order 2
and consists of modular automorphisms. -/
theorem row17_deck : IsCoveringMap (forget Table2Row17.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row17.Da_le_top) = 2 ∧
    ∀ x ∈ DiamondDeck.group Table2Row17.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row17.cover.1 Table2Row17.cover.2

/-- Table 2, row 24: an unramified covering of `X₀(200)` of degree 2; its deck group has order 2
and consists of modular automorphisms. -/
theorem row24_deck : IsCoveringMap (forget Table2Row24.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row24.Da_le_top) = 2 ∧
    ∀ x ∈ DiamondDeck.group Table2Row24.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row24.cover.1 Table2Row24.cover.2

/-- Table 2, row 5: an unramified covering of `X₀(98)` of degree 3; its deck group has order 3
and consists of modular automorphisms. -/
theorem row5_deck : IsCoveringMap (forget Table2Row5.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row5.Da_le_top) = 3 ∧
    ∀ x ∈ DiamondDeck.group Table2Row5.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row5.cover.1 Table2Row5.cover.2

/-- Table 2, row 14: an unramified covering of `X₀(150)` of degree 4; its deck group has order 4
and consists of modular automorphisms. -/
theorem row14_deck : IsCoveringMap (forget Table2Row14.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row14.Da_le_top) = 4 ∧
    ∀ x ∈ DiamondDeck.group Table2Row14.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row14.cover.1 Table2Row14.cover.2

/-- Table 2, row 15: an unramified covering of `X₀(162)` of degree 3; its deck group has order 3
and consists of modular automorphisms. -/
theorem row15_deck : IsCoveringMap (forget Table2Row15.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row15.Da_le_top) = 3 ∧
    ∀ x ∈ DiamondDeck.group Table2Row15.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row15.cover.1 Table2Row15.cover.2

/-- Table 2, row 18: an unramified covering of `X₀(175)` of degree 6; its deck group has order 6
and consists of modular automorphisms. -/
theorem row18_deck : IsCoveringMap (forget Table2Row18.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row18.Da_le_top) = 6 ∧
    ∀ x ∈ DiamondDeck.group Table2Row18.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row18.cover.1 Table2Row18.cover.2

/-- Table 2, row 19: an unramified covering of `X₀(175)` of degree 4; its deck group has order 4
and consists of modular automorphisms. -/
theorem row19_deck : IsCoveringMap (forget Table2Row19.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row19.Da_le_top) = 4 ∧
    ∀ x ∈ DiamondDeck.group Table2Row19.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row19.cover.1 Table2Row19.cover.2

/-- Table 2, row 20: an unramified covering of `X₀(175)` of degree 12; its deck group has order 12
and consists of modular automorphisms. -/
theorem row20_deck : IsCoveringMap (forget Table2Row20.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row20.Da_le_top) = 12 ∧
    ∀ x ∈ DiamondDeck.group Table2Row20.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row20.cover.1 Table2Row20.cover.2

/-- Table 2, row 26: an unramified covering of `X₀(200)` of degree 4; its deck group has order 4
and consists of modular automorphisms. -/
theorem row26_deck : IsCoveringMap (forget Table2Row26.Da_le_top) ∧
    Nat.card (DiamondDeck.group Table2Row26.Da_le_top) = 4 ∧
    ∀ x ∈ DiamondDeck.group Table2Row26.Da_le_top, IsModular x :=
  UnramifiedDecks.deck_of_unramified _ Table2Row26.cover.1 Table2Row26.cover.2

end Paper60.OpusFour.Table2Decks

#print axioms Paper60.OpusFour.Table2Decks.row2_deck
#print axioms Paper60.OpusFour.Table2Decks.row13_deck
#print axioms Paper60.OpusFour.Table2Decks.row17_deck
#print axioms Paper60.OpusFour.Table2Decks.row24_deck
#print axioms Paper60.OpusFour.Table2Decks.row5_deck
#print axioms Paper60.OpusFour.Table2Decks.row14_deck
#print axioms Paper60.OpusFour.Table2Decks.row15_deck
#print axioms Paper60.OpusFour.Table2Decks.row18_deck
#print axioms Paper60.OpusFour.Table2Decks.row19_deck
#print axioms Paper60.OpusFour.Table2Decks.row20_deck
#print axioms Paper60.OpusFour.Table2Decks.row26_deck
