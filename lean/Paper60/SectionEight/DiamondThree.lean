import Paper60.SectionEight.Diamond22

/-! # Excluding order three on X₁(22)

An automorphism of order three centralizes the normal group of diamonds.
Its common fixed points with the bielliptic involution therefore come in
fives. Their number is congruent to ten modulo three, but Riemann–Hurwitz
allows at most eight fixed points.
-/

namespace Paper60.SectionEight.Diamond22

open Subgroup MulAction DiamondFixed
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

private theorem commutes {A : Type*} [Group A] [Finite A] (D : Subgroup A) [D.Normal]
    (hd : Nat.card D = 5) (u : A) (hu : orderOf u = 3) : D ≤ centralizer {u} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : IsCyclic D := isCyclic_of_prime_card hd
  let f : A →* MulAut D := MulAut.conjNormal
  have h := orderOf_dvd_natCard (f u)
  rw [IsCyclic.card_mulAut, hd] at h
  have ho : orderOf (f u) ∣ 1 :=
    Nat.dvd_gcd ((orderOf_map_dvd f u).trans hu.dvd) h
  have he : f u = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho)
  intro x hx
  have hc : u * x * u⁻¹ = x := congrArg (fun a : MulAut D => (a ⟨x, hx⟩ : A)) he
  exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hc).symm

private theorem common {A Y : Type*} [Group A] [MulAction A Y]
    (w u d : A) (hc : w ∈ center A) (hw : Nat.card (fixedBy Y w) = 10)
    (hu : orderOf u = 3) (hd : orderOf d = 5) (hfree : ∀ x : Y, d • x ≠ x)
    (he : Commute d u) (hf : (fixedBy Y u).Finite)
    (hb : Nat.card (fixedBy Y u) ≤ 8) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Finite (fixedBy Y w) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (fixedBy Y u) := hf
  have stable (g : A) (x : Y) (hx : x ∈ fixedBy Y w) : g • x ∈ fixedBy Y w := by
    rw [mem_fixedBy, ← mul_smul, ← mem_center_iff.mp hc g, mul_smul, mem_fixedBy.mp hx]
  have h3 := Central48.fixed_mod hu (S := fixedBy Y w) (fun g _ => stable g)
  let T := fixedBy Y w ∩ fixedBy Y u
  have : Finite T := hf.subset Set.inter_subset_right
  have hle : zpowers d ≤ centralizer {u} :=
    zpowers_le.mpr (mem_centralizer_singleton_iff.mpr he)
  have h5 := Central48.fixed_mod hd (S := T) (by
    intro g hg x hx
    refine ⟨stable g x hx.1, ?_⟩
    rw [mem_fixedBy, ← mul_smul, ← (mem_centralizer_singleton_iff.mp (hle hg)).eq,
      mul_smul, mem_fixedBy.mp hx.2])
  have h0 : fixedBy Y d = ∅ := Set.eq_empty_of_forall_notMem hfree
  rw [h0, Set.inter_empty, show Nat.card (∅ : Set Y) = 0 by simp] at h5
  have hdvd := Nat.modEq_zero_iff_dvd.mp h5
  rw [hw] at h3
  change 10 % 3 = Nat.card T % 3 at h3
  have ht : Nat.card T ≤ Nat.card (fixedBy Y u) :=
    Nat.card_le_card_of_injective (Set.inclusion Set.inter_subset_right)
      (Set.inclusion_injective _)
  omega

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : MulAction G X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] finite_aut normal

theorem free_five : ∃ d : G, orderOf d = 5 ∧ d ∈ K ∧ ∀ x : X, d x ≠ x := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d, hd⟩ := exists_prime_orderOf_dvd_card' 5 card_deck.symm.dvd
  have ho : orderOf d.val = 5 := (orderOf_coe d).trans hd
  refine ⟨d, ho, d.property, DiamondDeck.free h DiamondCovers.cover_22.2 d.property ?_⟩
  intro he
  rw [he, orderOf_one] at ho
  contradiction

theorem three_not_dvd : ¬ 3 ∣ Nat.card G := by
  intro hdvd
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 hdvd
  obtain ⟨w, _, _, hc, hw, _⟩ := central_22
  obtain ⟨d, hd, hK, hf⟩ := free_five
  obtain ⟨hfin, hr⟩ := Central48.hurwitz_fixed_field (zpowers u) (mem_zpowers u)
    (by rw [hu]; decide) (fun _ hv _ _ => hv)
  rw [genus_field, Nat.card_zpowers, hu] at hr
  norm_num only [Nat.cast_ofNat] at hr
  have bound {g n : ℕ} (e : (10 : ℤ) = 3 * (2 * g - 2) + n * 2) : n ≤ 8 := by omega
  have hb := bound hr
  exact common (Y := X) w u d hc hw hu hd hf
    (mem_centralizer_singleton_iff.mp (commutes K card_deck u hu hK)) hfin hb

theorem possible_orders : Nat.card G = 20 ∨ Nat.card G = 40 ∨ Nat.card G = 80 := by
  have : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
    Finite.of_injective _ (Paper60.PlaceStab.autField (X := X)).symm.injective
  obtain ⟨w, _, hw, hc, hfix, _⟩ := central_22
  have hb := DiamondOrbit.bound genus_field w hw hc hfix twenty_dvd
  change Nat.card G ≤ 80 ∨ (Nat.card G = 120 ∧ _) at hb
  have hd := three_not_dvd
  have h20 := twenty_dvd
  have hp := Nat.card_pos (α := G)
  omega

end Paper60.SectionEight.Diamond22
