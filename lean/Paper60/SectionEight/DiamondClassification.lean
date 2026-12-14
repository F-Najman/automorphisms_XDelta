import Paper60.SectionEight.DiamondAction
import Paper60.SectionEight.DiamondFour
import Paper60.SectionEight.DiamondStabilizer
import Paper60.SectionEight.DiamondThree

/-! # The automorphism group of the compact analytic X₁(22)

The central bielliptic involution has ten fixed points. If eight divides
the group order, some point stabilizer contains a square root of that
involution. Riemann–Hurwitz forces four fixed points for this square root,
contradicting the free action of the normal group of diamonds.
-/

namespace Paper60.SectionEight.Diamond22

open Paper60.Analytic ClaudeWork.DescentModular DiamondFixed
open TauCeti TauCeti.RiemannSurface
open NormalizerLean (pmOne)

noncomputable section

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : MulAction G X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] finite_aut

theorem eight_not_dvd : ¬ 8 ∣ Nat.card G := by
  intro h8
  have : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
    Finite.of_injective _ (PlaceStab.autField (X := X)).symm.injective
  obtain ⟨w, _, hw, hc, hfix, _⟩ := central_22
  obtain ⟨u, hu, he, hx⟩ := DiamondStabilizer.exists_four w hw hc hfix h8
  subst w
  have h4 := DiamondFour.count genus_field u hu hx hfix
  exact DiamondAction.no_four (X := X) K normal card_deck
    (fun _ => DiamondDeck.free h DiamondCovers.cover_22.2) u hc hfix h4

theorem card_range : Nat.card descent.range = 4 := by
  have h8 := eight_not_dvd
  have hc := possible_orders
  have he := card_aut
  omega

/-- All twenty automorphisms of the compact analytic X₁(22) are modular. -/
theorem classification_22 :
    Nat.card (Aut (gammaDelta 22 (pmOne 22))) = 20 ∧
      ∀ u : Aut (gammaDelta 22 (pmOne 22)), IsModular u :=
  classification_iff.mpr card_range

/-- The liftable base automorphisms are exactly the modular ones. -/
theorem mem_range_iff (v : Base) : v ∈ descent.range ↔ IsModular v := by
  refine ⟨?_, modular_mem_range v⟩
  rintro ⟨u, rfl⟩
  exact (modular_iff u).mp (classification_22.2 u)

theorem card_modular_base : Nat.card {v : Base // IsModular v} = 4 := by
  rw [← Nat.card_congr (Equiv.subtypeEquivRight mem_range_iff)]
  exact card_range

open Classical in
/-- A modular base automorphism has five lifts. Every other base
automorphism has none. -/
theorem count_lifts (v : Base) :
    Nat.card {u : G // ∀ x, forget h (u x) = v (forget h x)} =
      if IsModular v then 5 else 0 := by
  split_ifs with hv
  · exact (DiamondModular.card_lifts (by decide) (by decide) v hv).trans
      DiamondCovers.cover_22.1
  · have : IsEmpty {u : G // ∀ x, forget h (u x) = v (forget h x)} := by
      refine ⟨fun u => hv ?_⟩
      exact (isModular_iff_of_descends (Subgroup.mem_zpowers _) h u.val v u.property).mp
        (classification_22.2 u.val)
    simp

end
end Paper60.SectionEight.Diamond22
