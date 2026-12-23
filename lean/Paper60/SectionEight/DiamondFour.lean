import Paper60.SectionEight.Central48Hurwitz

/-! # Fixed points of an automorphism of order four in genus six

For the cyclic action, every fixed point of the square contributes one
to the different, and each fixed point of the generator contributes two
more. If the square fixes ten points and the generator fixes at least
one, Riemann–Hurwitz gives exactly four fixed points of the generator.
-/

namespace Paper60.SectionEight.DiamondFour

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Subgroup MulAction
open scoped Manifold ContDiff

open Classical in
private theorem card_intersection {G : Type*} [Group G] {u : G} (hu : orderOf u = 4)
    (H : Subgroup G) :
    Nat.card (zpowers u ⊓ H : Subgroup G) =
      if u ∈ H then 4 else if u ^ 2 ∈ H then 2 else 1 := by
  by_cases h : u ∈ H
  · rw [ite_eq_left h, inf_eq_left.mpr (zpowers_le.mpr h), Nat.card_zpowers, hu]
  rw [ite_eq_right h]
  have hl : zpowers u ⊓ H ≤ zpowers (u ^ 2) := by
    rintro v ⟨hv, hv'⟩
    change v ∈ zpowers u at hv
    change v ∈ H at hv'
    have hf : IsOfFinOrder u := orderOf_ne_zero_iff.mp (by omega)
    rw [hf.mem_zpowers_iff_mem_range_orderOf, hu] at hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi' : i < 4 := Finset.mem_range.mp hi
    interval_cases i
    · rw [pow_zero]
      exact one_mem _
    · rw [pow_one] at hv'
      contradiction
    · exact mem_zpowers _
    · have h3 : u ^ 3 = u⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, show 3 + 1 = orderOf u from hu.symm, pow_orderOf_eq_one]
      rw [h3, inv_mem_iff] at hv'
      contradiction
  have hcard : Nat.card (zpowers (u ^ 2)) = 2 := by
    rw [Nat.card_zpowers, orderOf_pow' _ (by decide : 2 ≠ 0), hu]
    decide
  split_ifs with h2
  · rw [le_antisymm hl (zpowers_le.mpr ⟨pow_mem (mem_zpowers u) 2, h2⟩), hcard]
  · have : Finite (zpowers (u ^ 2)) := Nat.finite_of_card_ne_zero (by omega)
    have hd := card_dvd_of_le hl
    rw [hcard] at hd
    refine ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_right fun he ↦ ?_
    have heq := eq_of_le_of_card_ge hl (by omega)
    exact h2 (show u ^ 2 ∈ zpowers u ⊓ H from heq.symm ▸ mem_zpowers (u ^ 2)).2

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

local instance : MulAction B X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- In genus six, an automorphism of order four having a fixed point
and whose square has ten fixed points has exactly four fixed points. -/
theorem count (hg : TauCeti.genus ℂ FX = 6) (u : B) (hu : orderOf u = 4)
    (hx : ∃ x, u x = x) (hfix : Nat.card {x : X | (u ^ 2) x = x} = 10) :
    Nat.card {x : X | u x = x} = 4 := by
  classical
  let G := (zpowers u).map autField.toMonoidHom
  have hG : Nat.card G = 4 := by
    rw [show Nat.card G = Nat.card (zpowers u) from card_map_of_injective autField.injective,
      Nat.card_zpowers, hu]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (zpowers u) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hu]; decide)
  let E := IntermediateField.fixedField G
  have hFE := fixedField_isFunctionField G
  let D := Divisor.tameDifferent ℂ FX hFE
  have hr (x : X) : Place.ramificationIdx E (place x) =
      if u x = x then 4 else if (u ^ 2) x = x then 2 else 1 := by
    rw [Central48.ram_stab (zpowers u) x, card_intersection hu]
    rfl
  have hsub : {x : X | u x = x} ⊆ {x : X | (u ^ 2) x = x} := by
    intro x h
    change (u ^ 2) x = x
    rw [sq, Diffeomorph.mul_apply, show u x = x from h, show u x = x from h]
  have hs : (D.support : Set (Place ℂ FX)) = place '' {x : X | (u ^ 2) x = x} := by
    ext P
    obtain ⟨x, rfl⟩ := place_surjective P
    rw [Finset.mem_coe, Finsupp.mem_support_iff, show D (place x) = _ from
      Divisor.coeff_tameDifferent ℂ FX hFE (place x), hr, place_injective.mem_set_image,
      Set.mem_ofPred_eq]
    by_cases h : u x = x
    · simp [h, show (u ^ 2) x = x from hsub h]
    · by_cases h2 : (u ^ 2) x = x <;> simp [h, h2]
  have hc : D.support.card = 10 := by
    rw [← Set.ncard_coe_finset, hs, Set.ncard_image_of_injective _ place_injective,
      ← Nat.card_coe_set_eq, hfix]
  let S := place '' {x : X | u x = x}
  have hf : (D.support.filter (· ∈ S)).card = Nat.card {x : X | u x = x} := by
    have hset : (↑(D.support.filter (· ∈ S)) : Set (Place ℂ FX)) = S := by
      ext P
      rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hs]
      exact and_iff_right_of_imp (fun h ↦ Set.image_mono hsub h)
    rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ place_injective,
      Nat.card_coe_set_eq]
  have hdeg : Divisor.degree D = 10 + (Nat.card {x : X | u x = x} : ℤ) * 2 := by
    calc
      _ = ∑ P ∈ D.support, (1 + if P ∈ S then (2 : ℤ) else 0) := by
        rw [Divisor.degree_eq_sum_support]
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        obtain ⟨x, h2, rfl⟩ := hs ▸ (show P ∈ (D.support : Set (Place ℂ FX)) from hP)
        rw [show D (place x) = _ from Divisor.coeff_tameDifferent ℂ FX hFE (place x),
          hr, place_degree_eq_one, show place x ∈ S ↔ u x = x from place_injective.mem_set_image,
          ite_eq_left (show (u ^ 2) x = x from h2)]
        split_ifs <;> norm_num
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, hc, hf]
        simp
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE
    (MeromorphicFunction.isFunctionField (X := X))
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ FX)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank, ← IsGaloisGroup.card_eq_finrank G E FX, hg, hG, hdeg] at hRH
  have hfin : {x : X | u x = x}.Finite :=
    (Set.Finite.of_finite_image (by rw [← hs]; exact D.support.finite_toSet)
      place_injective.injOn).subset hsub
  have hpos : 0 < Nat.card {x : X | u x = x} :=
    Nat.card_pos_iff.mpr ⟨Set.nonempty_coe_sort.mpr hx, hfin⟩
  norm_num only [Nat.cast_ofNat] at hRH
  omega

end Paper60.SectionEight.DiamondFour
