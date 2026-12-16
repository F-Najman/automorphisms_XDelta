import Paper60.OpusFour.TripleCovers
import Paper60.OpusFour.Table1Mask

/-! # Deck groups of the unramified covers in Table 1, rows 5, 9, 14 and 30

`deck_of_unramified`: if the forgetful map `X_Δ(N) → X_E(N)` has degree `d` and ramification
degree `0`, then it is a covering map, its deck group (`SectionEight.DiamondDeck.group`) has order
`d`, and every deck transformation is modular.

`Table1Mask` gives degree and ramification degree `0` for Table 1, rows 5 (`X_Δ(26) → X₀(26)`,
degree 3), 9 (`X_Δ(31) → X₀(31)`, degree 5), 14 (`X_Δ(37) → X₀(37)`, degree 3) and 30
(`X_Δ(63) → X₀(63)`, degree 2). The deck groups therefore have orders 3, 5, 3 and 2, and for
the prime degrees they are cyclic.

For rows 5 and 9, `row5_of_normal` and `row9_of_normal` give the full orders 12 and 10 under two
hypotheses: the deck group is normal in `Aut(X_Δ(N))`, and every automorphism of `X₀(26)`,
respectively `X₀(31)`, is modular. Neither hypothesis is proved here. Rows 14 and 30 have no such
statement: `X₀(37)` and `X₀(63)` have non-modular automorphisms. -/

noncomputable section

namespace Paper60.OpusFour.UnramifiedDecks

open TauCeti TauCeti.RiemannSurface Analytic ClaudeWork.DescentModular Yang37.Descent
open Paper60.SectionEight

/-- **An unramified forgetful map is a covering map with a deck group of order the degree,
consisting of modular automorphisms.** -/
theorem deck_of_unramified {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E) {d : ℕ}
    (hdeg : degree (forget h) = d) (hR : ramificationDegree (forget h) = 0) :
    IsCoveringMap (forget h) ∧ Nat.card (DiamondDeck.group h) = d ∧
      ∀ x ∈ DiamondDeck.group h, IsModular x := by
  let := (gammaDelta N D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have hcov : IsCoveringMap (forget h) :=
    (forget h).isCoveringMap_iff_ramificationDegree_eq_zero.mpr hR
  exact ⟨hcov, (DiamondDeck.card_group h hcov).trans hdeg, fun _ hx ↦ DiamondDeck.modular h hcov hx⟩

/-- A deck group of prime order is cyclic. -/
theorem isCyclic_of_card {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E) {p : ℕ}
    [Fact p.Prime] (hc : Nat.card (DiamondDeck.group h) = p) : IsCyclic (DiamondDeck.group h) :=
  isCyclic_of_prime_card hc

/-! ### Table 1, row 5: `X_Δ(26) → X₀(26)` -/

open Table1Mask in
/-- **Row 5: an unramified covering of `X₀(26)` of degree three with a cyclic deck group of
order three, consisting of modular automorphisms.** -/
theorem row5_deck : IsCoveringMap (forget T1Row5.Da_le_top) ∧
    Nat.card (DiamondDeck.group T1Row5.Da_le_top) = 3 ∧
    IsCyclic (DiamondDeck.group T1Row5.Da_le_top) ∧
    ∀ x ∈ DiamondDeck.group T1Row5.Da_le_top, IsModular x := by
  obtain ⟨hcov, hc, hm⟩ := deck_of_unramified T1Row5.Da_le_top T1Row5.cover.1 T1Row5.cover.2
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact ⟨hcov, hc, isCyclic_of_card _ hc, hm⟩

open Table1Mask in
/-- **Row 5, conditional**: if the deck group is normal and every automorphism of `X₀(26)` is
modular, then `X_Δ(26)` has exactly 12 automorphisms, all modular. -/
theorem row5_of_normal
    (hnorm : ∀ u : Aut T1Row5.H, u ∈ DiamondDeck.norm T1Row5.Da_le_top)
    (hbase : ∀ v : Aut (gammaDelta 26 ⊤), IsModular v) :
    Nat.card (Aut T1Row5.H) = 12 ∧ ∀ u : Aut T1Row5.H, IsModular u := by
  have hmod : ∀ u : Aut T1Row5.H, IsModular u :=
    TripleCovers.all_modular_of_normal T1Row5.Da_le_top T1Row5.neg_one_mem_Da row5_deck.1 hnorm
      hbase
  refine ⟨?_, hmod⟩
  have hc : Nat.card {u : Aut T1Row5.H // IsModular u} = 12 := by
    have h := Paper60.table1_modularAutomorphisms (5 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-! ### Table 1, row 9: `X_Δ(31) → X₀(31)` -/

open Table1Mask in
/-- **Row 9: an unramified covering of `X₀(31)` of degree five with a cyclic deck group of
order five, consisting of modular automorphisms.** -/
theorem row9_deck : IsCoveringMap (forget T1Row9.Da_le_top) ∧
    Nat.card (DiamondDeck.group T1Row9.Da_le_top) = 5 ∧
    IsCyclic (DiamondDeck.group T1Row9.Da_le_top) ∧
    ∀ x ∈ DiamondDeck.group T1Row9.Da_le_top, IsModular x := by
  obtain ⟨hcov, hc, hm⟩ := deck_of_unramified T1Row9.Da_le_top T1Row9.cover.1 T1Row9.cover.2
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨hcov, hc, isCyclic_of_card _ hc, hm⟩

open Table1Mask in
/-- **Row 9, conditional**: if the deck group is normal and every automorphism of `X₀(31)` is
modular, then `X_Δ(31)` has exactly 10 automorphisms, all modular. -/
theorem row9_of_normal
    (hnorm : ∀ u : Aut T1Row9.H, u ∈ DiamondDeck.norm T1Row9.Da_le_top)
    (hbase : ∀ v : Aut (gammaDelta 31 ⊤), IsModular v) :
    Nat.card (Aut T1Row9.H) = 10 ∧ ∀ u : Aut T1Row9.H, IsModular u := by
  have hmod : ∀ u : Aut T1Row9.H, IsModular u :=
    TripleCovers.all_modular_of_normal T1Row9.Da_le_top T1Row9.neg_one_mem_Da row9_deck.1 hnorm
      hbase
  refine ⟨?_, hmod⟩
  have hc : Nat.card {u : Aut T1Row9.H // IsModular u} = 10 := by
    have h := Paper60.table1_modularAutomorphisms (9 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-! ### Table 1, rows 14 and 30: `X_Δ(37) → X₀(37)` and `X_Δ(63) → X₀(63)` -/

open Table1Mask in
/-- Row 14: an unramified covering of `X₀(37)` of degree three with a cyclic deck group of order
three, consisting of modular automorphisms. -/
theorem row14_deck : IsCoveringMap (forget T1Row14.Da_le_top) ∧
    Nat.card (DiamondDeck.group T1Row14.Da_le_top) = 3 ∧
    IsCyclic (DiamondDeck.group T1Row14.Da_le_top) ∧
    ∀ x ∈ DiamondDeck.group T1Row14.Da_le_top, IsModular x := by
  obtain ⟨hcov, hc, hm⟩ := deck_of_unramified T1Row14.Da_le_top T1Row14.cover.1 T1Row14.cover.2
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact ⟨hcov, hc, isCyclic_of_card _ hc, hm⟩

open Table1Mask in
/-- Row 30: an unramified double covering of `X₀(63)`, with a deck group of order two consisting
of modular automorphisms. -/
theorem row30_deck : IsCoveringMap (forget T1Row30.Da_le_top) ∧
    Nat.card (DiamondDeck.group T1Row30.Da_le_top) = 2 ∧
    ∀ x ∈ DiamondDeck.group T1Row30.Da_le_top, IsModular x :=
  deck_of_unramified T1Row30.Da_le_top T1Row30.cover.1 T1Row30.cover.2

end Paper60.OpusFour.UnramifiedDecks

#print axioms Paper60.OpusFour.UnramifiedDecks.deck_of_unramified
#print axioms Paper60.OpusFour.UnramifiedDecks.row5_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row5_of_normal
#print axioms Paper60.OpusFour.UnramifiedDecks.row9_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row9_of_normal
#print axioms Paper60.OpusFour.UnramifiedDecks.row14_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row30_deck
