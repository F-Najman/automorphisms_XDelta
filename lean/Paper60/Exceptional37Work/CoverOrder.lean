import Paper60.Exceptional37Work.CoverDeck
import Paper60.Exceptional37Work.CoverInversion
import Paper60.Exceptional37Work.CoverHurwitz
import Paper60.Exceptional37Work.CoverSignature
import Paper60.Exceptional37Work.PencilObstruction
import Paper60.Exceptional37Work.Cover48

/-! # `X_Δ₃₇(37)`: the automorphism count — status

Proved unconditionally here (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `Level37.analyticGenus_cover`, `Level37.coverField_genus`: `X_Δ₃₇(37)` has genus four.
* `Level37.finiteCoverAut`: its automorphism group is finite.
* `twelve_le_card_delta37_aut`: **at least twelve automorphisms** — the three lifts of each of
  the four automorphisms `1, Uw, ι, ι ∘ Uw` of `X₀(37)`.
* `Level37.card_descends_eq_twelve`: **exactly twelve automorphisms descend** to `X₀(37)`.
* `card_delta37_aut_eq_twelve_iff_descends`: `#Aut = 12` iff every automorphism descends.
* `card_delta37_aut_eq_twelve_iff_fpf`: `#Aut = 12` iff every fixed-point-free automorphism of
  order three is a deck transformation (`Level37.FpfOrderThreeAreDeck`).

Stage 3 (2026-12-04):

* `card_coverAut_eq'`: `#Aut = 12 m` with `m ≡ 1 (mod 3)`: the deck group `D` is a Sylow
  `3`-subgroup with normalizer the twelve descending automorphisms (`CoverSylow.lean`).
* `card_delta37_aut_eq_twelve_iff_orderThree'`: `#Aut = 12` iff every automorphism of order three
  is a deck transformation (every automorphism of order three is fixed-point free).
* `card_coverAut_mem''`: `#Aut ∈ {12, 48, 120, 192}` (Hurwitz `≤ 252`; the cases `12 p`,
  `p = 7, 13, 19`, are excluded because the Fricke lift inverts `D`, `CoverInversion.lean`).
* `Pencil.no_pencil_finite`, `Pencil.no_pencil_infinite` (`PencilObstruction.lean`): the curve
  `X₀(37)` admits no degree-four map `ℙ¹ₓ → ℙ¹` totally ramified at one point with three fibers
  `[2,1,1]` whose simple points are the six Weierstrass points.  This is the explicit
  obstruction to the `S₅` case (see `NOTES.md`).

Stage 4 (2026-12-04):

* `TauCeti.exists_hurwitz_data` (`CoverHurwitz.lean`): Riemann–Hurwitz for `F → F^G`, `G` any
  finite group of automorphisms, with branch indices `≥ 2`, dividing `|G|` and dividing the order
  of a place stabilizer.
* `card_coverAut_mem'''`: `#Aut ∈ {12, 48, 120}` (`192` has no Riemann–Hurwitz solution).
* `Level37.autField`, `Level37.not_three_dvd_card_stabilizer` (`CoverSignature.lean`): no place
  of the function field has a stabilizer of order divisible by `3` (fixed places are fixed points;
  elements of order three are fixed-point free).
* `signature_of_card_eq_48'`, `signature_of_card_eq_120'`: in the two remaining cases `X/Aut` has
  genus `0` with branch indices `{2, 4, 8}`, resp. `{2, 4, 5}`.

Stage 5 (2026-12-04):

* `CoverLefschetz.lean`: inertia groups are cyclic (`isCyclic_ramificationGroup_zero`), and
  Riemann–Hurwitz holds in fixed-point form (`lefschetz_field`,
  `2g - 2 = |G| (2γ - 2) + ∑_{h ≠ 1} #Fix(h)`); the order-eight case `lefschetz_cyclic_eight`;
  `exists_orderOf_eight_fixed`.
* `Cover48.lean`: **`card_coverAut_ne_48'`**.  An element `g` of order `8` with a fixed point
  exists; `g⁴` normalizes all four Sylow `3`-subgroups and hence centralizes `D`
  (`pow_four_commute_deck`), so `3 ∣ #Fix(g⁴)`; with the parity constraints on the fixed-point
  sets of `g, g², g⁴` this contradicts `7a + 3b + c = 22`.
* `card_coverAut_mem_two'`: `#Aut ∈ {12, 120}`;
  `card_delta37_aut_of_ne_120`: `#Aut ≠ 120 → #Aut = 12` (conditional).

**Not proved**: the unconditional
`card_delta37_aut : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12`.  Missing:
`Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120` (signature `(0; 2,4,5)`; needs the
reduction to the pencil identity of `PencilObstruction.lean`, or another explicit invariant
distinguishing `X_Δ₃₇(37)` from Bring's curve). -/

namespace Paper60

open Level37

/-- **Lower bound**: `X_Δ₃₇(37)` has at least twelve automorphisms. -/
theorem twelve_le_card_delta37_aut' :
    12 ≤ Nat.card (Analytic.Aut (gammaDelta 37 delta37)) :=
  twelve_le_card_delta37_aut

/-- `#Aut(X_Δ₃₇(37)) = 12` exactly when every automorphism descends along the forgetful map
`X_Δ₃₇(37) → X₀(37)`. -/
theorem card_delta37_aut_eq_twelve_iff_descends :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 ↔
      ∀ u : Analytic.Aut (gammaDelta 37 delta37),
        ∃ a : Analytic.Aut (gammaDelta 37 ⊤), ∀ x, forgetful (u x) = a (forgetful x) :=
  card_delta37_aut_eq_twelve_iff

/-- `#Aut(X_Δ₃₇(37)) = 12` exactly when every fixed-point-free automorphism of order three of
`X_Δ₃₇(37)` lies over the identity of `X₀(37)`. -/
theorem card_delta37_aut_eq_twelve_iff_fpf' :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 ↔
      ∀ v : Analytic.Aut (gammaDelta 37 delta37), orderOf v = 3 → (∀ x, v x ≠ x) →
        ∀ x, forgetful (v x) = forgetful x :=
  card_delta37_aut_eq_twelve_iff_fpf

/-- **Conditional count**: given that fixed-point-free automorphisms of order three are deck
transformations, `X_Δ₃₇(37)` has exactly twelve automorphisms. -/
theorem card_delta37_aut_of_fpf'
    (h : ∀ v : Analytic.Aut (gammaDelta 37 delta37), orderOf v = 3 → (∀ x, v x ≠ x) →
      ∀ x, forgetful (v x) = forgetful x) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 :=
  card_delta37_aut_eq_twelve_iff_fpf'.mpr h

/-- `#Aut(X_Δ₃₇(37)) = 12 m` with `m ≡ 1 (mod 3)`. -/
theorem card_coverAut_eq' :
    ∃ m : ℕ, Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 * m ∧ m % 3 = 1 :=
  card_coverAut_eq

/-- `#Aut(X_Δ₃₇(37)) = 12` iff every automorphism of order three is a deck transformation of
`X_Δ₃₇(37) → X₀(37)`. -/
theorem card_delta37_aut_eq_twelve_iff_orderThree' :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 ↔
      ∀ v : Analytic.Aut (gammaDelta 37 delta37), orderOf v = 3 →
        ∀ x, forgetful (v x) = forgetful x :=
  card_eq_twelve_iff_orderThree_mem_deck

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 48, 120, 192}`.** -/
theorem card_coverAut_mem'' :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ∈ ({12, 48, 120, 192} : Finset ℕ) :=
  card_coverAut_mem'

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 48, 120}`**: `192` is excluded by Riemann–Hurwitz for
`X_Δ₃₇(37) → X_Δ₃₇(37)/Aut` (`CoverHurwitz.lean`). -/
theorem card_coverAut_mem''' :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ∈ ({12, 48, 120} : Finset ℕ) :=
  card_coverAut_mem_three

/-- If `#Aut(X_Δ₃₇(37)) = 48`, then `X/Aut` has genus `0` and branch indices `{2, 4, 8}`. -/
theorem signature_of_card_eq_48' (h : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 48) :
    TauCeti.genus ℂ ↥(IntermediateField.fixedField
      (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField))) = 0 ∧
      ∃ e : Multiset ℕ, e = {2, 4, 8} ∧
        (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ∧ ¬ 3 ∣ n) ∧
        (Nat.card (Analytic.Aut (gammaDelta 37 delta37)) : ℚ) *
          (2 * (0 : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6 :=
  signature_of_card_eq_48 h

/-- If `#Aut(X_Δ₃₇(37)) = 120`, then `X/Aut` has genus `0` and branch indices `{2, 4, 5}`. -/
theorem signature_of_card_eq_120' (h : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 120) :
    TauCeti.genus ℂ ↥(IntermediateField.fixedField
      (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField))) = 0 ∧
      ∃ e : Multiset ℕ, e = {2, 4, 5} ∧
        (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ∧ ¬ 3 ∣ n) ∧
        (Nat.card (Analytic.Aut (gammaDelta 37 delta37)) : ℚ) *
          (2 * (0 : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6 :=
  signature_of_card_eq_120 h

/-- **`#Aut(X_Δ₃₇(37)) ≠ 48`** (`Cover48.lean`). -/
theorem card_coverAut_ne_48' : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 48 :=
  card_coverAut_ne_48

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 120}`.** -/
theorem card_coverAut_mem_two' :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ∈ ({12, 120} : Finset ℕ) :=
  card_coverAut_mem_two

/-- **Conditional count**: if `X_Δ₃₇(37)` does not have `120` automorphisms, it has exactly
twelve.  (The case `120` is the only one left open.) -/
theorem card_delta37_aut_of_ne_120
    (h : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 := by
  have hm := card_coverAut_mem_two'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

end Paper60

#print axioms Paper60.twelve_le_card_delta37_aut'
#print axioms Paper60.Level37.analyticGenus_cover
#print axioms Paper60.Level37.card_descends_eq_twelve
#print axioms Paper60.card_delta37_aut_eq_twelve_iff_descends
#print axioms Paper60.card_delta37_aut_eq_twelve_iff_fpf'
#print axioms Paper60.card_delta37_aut_of_fpf'
#print axioms Paper60.card_coverAut_eq'
#print axioms Paper60.card_delta37_aut_eq_twelve_iff_orderThree'
#print axioms Paper60.card_coverAut_mem''
#print axioms Paper60.card_coverAut_mem'''
#print axioms TauCeti.exists_hurwitz_data
#print axioms Paper60.Level37.not_three_dvd_card_stabilizer
#print axioms Paper60.signature_of_card_eq_48'
#print axioms Paper60.signature_of_card_eq_120'
#print axioms Paper60.Level37.Pencil.no_pencil_finite
#print axioms Paper60.Level37.Pencil.no_pencil_infinite
#print axioms Paper60.Level37.lefschetz_field
#print axioms Paper60.card_coverAut_ne_48'
#print axioms Paper60.card_coverAut_mem_two'
#print axioms Paper60.card_delta37_aut_of_ne_120
