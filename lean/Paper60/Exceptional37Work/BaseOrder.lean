import Paper60.Exceptional37Work.BaseLower
import Paper60.Exceptional37Work.BaseModelDegree
import Paper60.Exceptional37Work.Model37

/-! # `X₀(37)` has exactly four automorphisms

`card_gamma0_37_aut : Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) = 4`, unconditionally.

* lower bound: `Base37.four_le_card_aut37` — identity, Fricke `Uw`, the hyperelliptic involution,
  and their product;
* the Mazur–Swinnerton-Dyer model `Base37.msdModel37`: the meromorphic function field of the
  actual compact curve `X₀(37) = Analytic.Curve (gammaDelta 37 ⊤)` contains a nonconstant `x` and
  a `y` with `y² = -x⁶ - 9x⁴ - 11x² + 37` (`Model37.lean`: ratios of the weight-two theta series
  of three quaternary lattices of level `37`, related by a weight-eight quartic proved by the
  Sturm bound in `Relation37.lean`);
* upper bound: `Base37.Upper.card_algEquiv_le_four_of_model` — the stabilizer in `PGL₂(ℂ)` of the
  six branch points `±x, ±y, ±z` is `{w ↦ ±w}` (`Base37.Stab.stabilizer`), so every automorphism
  of the function field sends `x ↦ ±x`, and the kernel of restriction to `ℂ(x)` has order two. -/

namespace Paper60

open TauCeti Polynomial

namespace Base37

/-- **The Mazur–Swinnerton-Dyer model on the actual curve**: the meromorphic function field of
`X₀(37)` contains a nonconstant `x` and a `y` with `y² = -x⁶ - 9x⁴ - 11x² + 37`. -/
def MSDModel37 : Prop :=
  ∃ x y : Field37, x ∉ Set.range (algebraMap ℂ Field37) ∧
    y ^ 2 = -x ^ 6 - 9 * x ^ 4 - 11 * x ^ 2 + 37

/-- The model holds (`Model37.lean`). -/
theorem msdModel37 : MSDModel37 := msd_exists

theorem transcendental_of_not_mem_range {x : Field37}
    (hx : x ∉ Set.range (algebraMap ℂ Field37)) : Transcendental ℂ x := by
  intro halg
  apply hx
  have hint : IsIntegral ℂ x := halg.isIntegral
  have : IsIntegrallyClosedIn ℂ Field37 := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  exact ⟨c, hc⟩

/-- **Upper bound from the model.** -/
theorem card_aut37_le_four_of_model (h : MSDModel37) :
    Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) ≤ 4 := by
  obtain ⟨x, y, hx, hy⟩ := h
  rw [card_aut37_eq_card_fieldAut]
  refine Upper.card_algEquiv_le_four_of_model field37_isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed field37_genus (transcendental_of_not_mem_range hx) (y := y) ?_
  rw [hy]
  simp only [Upper.sexticPoly, map_add, map_sub, map_neg, map_mul, map_pow, aeval_X,
    map_ofNat]

end Base37

/-- `X₀(37)` has exactly four automorphisms, given the Mazur–Swinnerton-Dyer model. -/
theorem card_gamma0_37_aut_of_model (h : Base37.MSDModel37) :
    Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) = 4 :=
  le_antisymm (Base37.card_aut37_le_four_of_model h) Base37.four_le_card_aut37

/-- **`X₀(37)` has exactly four automorphisms.** -/
theorem card_gamma0_37_aut : Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) = 4 :=
  card_gamma0_37_aut_of_model Base37.msdModel37

end Paper60

#print axioms Paper60.Base37.four_le_card_aut37
#print axioms Paper60.Base37.card_aut37_le_four_of_model
#print axioms Paper60.Base37.msdModel37
#print axioms Paper60.card_gamma0_37_aut_of_model
#print axioms Paper60.card_gamma0_37_aut
