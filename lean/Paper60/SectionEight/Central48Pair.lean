import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import Paper60.SectionEight.Central48Deck
import Paper60.SectionEight.Central48Matrices
import Paper60.SectionEight.Central48Hurwitz
import Paper60.SectionEight.Central48Bounds
import Paper60.SectionEight.CentralNormalizer
import Paper60.ClaudeWork.CorollaryX1

/-! # Two distinct unramified double quotients at level 24

If both quotients have only modular automorphisms, the centralizers of
the two deck involutions coincide with the modular subgroup. An element
conjugating the involutions would induce an isomorphism of the quotients.
This makes the fixed-point exclusion applicable to the full group.
-/

namespace Paper60.SectionEight.Central48Pair

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.Analytic ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped Manifold ContDiff

noncomputable section

abbrev H := gammaDelta 24 (pmOne 24)
abbrev X := Curve H
abbrev G := Aut H

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {D E : Subgroup (ZMod 24)ˣ}

/-- Nonisomorphic double quotients provide the two nonconjugate free involutions. -/
theorem pair (hD : pmOne 24 ≤ D) (hE : pmOne 24 ≤ E)
    (h₁ : degree (forget hD) = 2 ∧ IsCoveringMap (forget hD))
    (h₂ : degree (forget hE) = 2 ∧ IsCoveringMap (forget hE))
    (m₁ : ∀ v : Aut (gammaDelta 24 D), IsModular v)
    (m₂ : ∀ v : Aut (gammaDelta 24 E), IsModular v)
    (hne : ∀ _ : Curve (gammaDelta 24 D) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Curve (gammaDelta 24 E), False) :
    ∃ d e : G, orderOf d = 2 ∧ orderOf e = 2 ∧ (∀ x, d x ≠ x) ∧ (∀ x, e x ≠ x) ∧
      (∀ u, Commute u d ↔ IsModular u) ∧ (∀ u, Commute u e ↔ IsModular u) ∧ ¬ IsConj d e := by
  obtain ⟨d, hd, hdf, -, hdp, hdm⟩ :=
    Central48Deck.exists_involution D hD h₁.1 h₁.2 m₁
  obtain ⟨e, he, hef, -, hep, hem⟩ :=
    Central48Deck.exists_involution E hE h₂.1 h₂.2 m₂
  refine ⟨d, e, hd, he, hdf, hef, hdm, hem, ?_⟩
  intro hc
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  have hge (y : X) : g (d y) = e (g y) :=
    congrArg (fun u : G => u y) (mul_inv_eq_iff_eq_mul.mp hg)
  let f := forget hE
  have hnc : ∃ x y, (f ∘ g) x ≠ (f ∘ g) y := by
    obtain ⟨x, y, hxy⟩ := f.nonconstant
    exact ⟨g.symm x, g.symm y, by simpa using hxy⟩
  let fg := FiniteHolomorphicMap.ofMDifferentiable
    (f.holomorphic.comp (g.mdifferentiable (by simp))) hnc
  have hcompat (x y : X) : forget hD x = forget hD y ↔ fg x = fg y := by
    change forget hD x = forget hD y ↔ forget hE (g x) = forget hE (g y)
    have hi (a b : X) : g a = g b ↔ a = b := g.injective.eq_iff
    rw [hdp, hep, ← hge, hi, hi]
  obtain ⟨v, -, -⟩ := (forget hD).existsUnique_biholomorph_comp_eq fg hcompat
  exact hne v

/-- At genus five these involutions force all sixteen automorphisms to be modular. -/
theorem classification (hg : TauCeti.genus ℂ (MeromorphicFunction X) = 5)
    (d e : G) (hd : orderOf d = 2) (he : orderOf e = 2)
    (hdf : ∀ x, d x ≠ x) (hef : ∀ x, e x ≠ x)
    (hdm : ∀ u, Commute u d ↔ IsModular u) (hem : ∀ u, Commute u e ↔ IsModular u)
    (hne : ¬ IsConj d e) : Nat.card G = 16 ∧ ∀ u : G, IsModular u := by
  let M := Subgroup.centralizer ({d} : Set G)
  have hmem (u : G) : u ∈ M ↔ IsModular u :=
    Subgroup.mem_centralizer_singleton_iff.trans (hdm u)
  have hec : Subgroup.centralizer ({e} : Set G) = M := by
    ext u
    exact Subgroup.mem_centralizer_singleton_iff.trans ((hem u).trans (hmem u).symm)
  have hM : Nat.card M = 16 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hmem),
      ClaudeWork.CorollaryX1.card_modularAut_X1 24 (by decide) (by decide)]
    decide +kernel
  obtain ⟨a, b, ha, hb, hab, ha2, hbf, habf⟩ := Central48Matrices.witnesses
  have haM := (hmem a).mpr ha
  have hbM := (hmem b).mpr hb
  have hnc : ¬ IsMulCommutative M := fun h =>
    hab (congrArg Subtype.val (h.is_comm.comm ⟨a, haM⟩ ⟨b, hbM⟩))
  have : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
    finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
      isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
        (by rw [hg]; decide)
  have : Finite G := Finite.of_injective _ (PlaceStab.autField (X := X)).injective
  have hn := CentralNormalizer.normalizer_eq M hM hnc
    (show d ≠ 1 by intro h; rw [h, orderOf_one] at hd; contradiction)
    (show e ≠ 1 by intro h; rw [h, orderOf_one] at he; contradiction)
    rfl hec (fun g h => hne (isConj_iff.mpr ⟨g, h⟩))
  have h48 := Central48.exclude hg hM hn rfl hec hne hd he hdf hef haM hbM hab ha2 hbf habf
  have h16 : Nat.card G = 16 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, h48, or_false] using
      Central80.two_orders hg M hM hn
  have htop : M = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hM, h16])
  exact ⟨h16, fun u => (hmem u).mp (htop.symm ▸ Subgroup.mem_top u)⟩

end
end Paper60.SectionEight.Central48Pair
