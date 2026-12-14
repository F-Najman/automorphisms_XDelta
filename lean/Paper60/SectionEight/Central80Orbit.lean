import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.SectionEight.CentralRamification
import Mathlib.Combinatorics.Pigeonhole

/-! # A branch orbit with Sylow stabilizers

At orders 80, 144 and 336 the signature forces an orbit with full
Sylow stabilizer of order 5, 9 or 7. Count that orbit by stabilizer, bounding
the size of each fibre by Riemann–Hurwitz for the stabilizer subgroup.
-/

namespace Paper60.SectionEight.Central80

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)

private def stabilizer (P : Place ℂ FX) : Subgroup A where
  carrier := {u | P.map u = P}
  one_mem' := Place.map_refl P
  mul_mem' := by
    intro a b ha hb
    change P.map (a * b) = P
    rw [show P.map (a * b) = (P.map b).map a by rw [Place.map_map]; rfl,
      show P.map b = P from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change P.map a⁻¹ = P
    conv_lhs => rw [← show P.map a = P from ha]
    rw [← show P.map (a⁻¹ * a) = (P.map a).map a⁻¹ by rw [Place.map_map]; rfl, inv_mul_cancel]
    exact Place.map_refl P

private theorem card_fix (H : Subgroup A) [Finite H] (P : Place ℂ FX) :
    Nat.card {u : H // P.map (u : A) = P} =
      Place.ramificationIdx (IntermediateField.fixedField H) P := by
  rw [← card_stabilizer_eq_ramificationIdx H P]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (galEquiv H).toEquiv fun σ ↦ ?_)
  rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map]
  change _ ↔ P.map ((galEquiv H σ : H) : A) = P
  rw [coe_galEquiv]

variable [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

private theorem card_stab (P : Place ℂ FX) :
    Nat.card (stabilizer P) = Place.ramificationIdx E P := by
  rw [← card_fix (⊤ : Subgroup A) P]
  exact Nat.card_congr
    { toFun := fun h ↦ ⟨⟨h.1, Subgroup.mem_top _⟩, h.2⟩
      invFun := fun h ↦ ⟨h.1.1, h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The total contribution of all points with a given stabilizer is at most `2g − 2 + 2m`. -/
private theorem bound_stab {b : ℕ} (hg : 2 * (genus ℂ FX : ℤ) - 2 = b) (H : Subgroup A)
    {m : ℕ} (hm : 1 < m) (hc : Nat.card H = m)
    (s : Finset (Place ℂ FX)) (hs : ∀ P ∈ s, stabilizer P = H) :
    s.card * (m - 1) ≤ b + 2 * m := by
  classical
  let L := IntermediateField.fixedField H
  have hL : IsFunctionField ℂ L := fixedField_isFunctionField H
  have hF := MeromorphicFunction.isFunctionField (X := X)
  let D := Divisor.tameDifferent ℂ FX hL
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hL hF
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ L)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ FX)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ L P)
  rw [geometricDegree_eq_finrank, ← IsGaloisGroup.card_eq_finrank H L FX, hc, hg] at hRH
  have hram (P : Place ℂ FX) (hP : P ∈ s) : Place.ramificationIdx L P = m := by
    rw [← card_fix H P]
    have hall (u : H) : P.map (u : A) = P := by
      change (u : A) ∈ stabilizer P
      rw [hs P hP]
      exact u.property
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), hc]
  have hsub : s ⊆ D.support := by
    intro P hP
    rw [Finsupp.mem_support_iff, show D P = _ from Divisor.coeff_tameDifferent ℂ FX hL P,
      hram P hP]
    omega
  have hdeg : Divisor.degree D = ∑ P ∈ D.support, ((Place.ramificationIdx L P : ℤ) - 1) := by
    rw [Divisor.degree_eq_sum_support]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [show D P = _ from Divisor.coeff_tameDifferent ℂ FX hL P, place_degree_eq_one]
    simp
  have hle : (s.card : ℤ) * (m - 1 : ℤ) ≤ Divisor.degree D := by
    rw [hdeg]
    calc
      _ = ∑ P ∈ s, ((Place.ramificationIdx L P : ℤ) - 1) := by
        rw [Finset.sum_congr rfl (fun P hP => congrArg (fun n : ℕ => (n : ℤ) - 1) (hram P hP)),
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun P _ _ => by have := Place.ramificationIdx_pos L P; omega)
  have h : (s.card : ℤ) * (m - 1 : ℤ) ≤ b + 2 * m := by
    change (b : ℤ) = (m : ℤ) * (2 * (genus ℂ L : ℤ) - 2) +
      Divisor.degree D at hRH
    nlinarith [show (0 : ℤ) ≤ ↑m * (genus ℂ L : ℤ) by positivity]
  have hcast : ((m - 1 : ℕ) : ℤ) = ↑m - 1 := by rw [Nat.cast_sub hm.le, Nat.cast_one]
  rw [← hcast] at h
  exact_mod_cast h

/-- Count a branch orbit by its Sylow stabilizers. -/
theorem orbit_bound_of_genus {b : ℕ} (hg : 2 * (genus ℂ FX : ℤ) - 2 = b) {p m k r : ℕ} [Fact p.Prime]
    (hcard : Nat.card A = r * m) (hm : 1 < m)
    (hpow : p ^ (Nat.card A).factorization p = m) (hk : b + 2 * m < (k + 1) * (m - 1))
    (P : Place ℂ FX) (he : Place.ramificationIdx E P = m) :
    r ≤ Nat.card (Sylow p A) * k := by
  classical
  let := Fintype.ofFinite (Sylow p A)
  have hfin := Place.finite_setOf_restrict_eq (k' := ℂ) (F' := FX) ℂ E (P.restrict ℂ E)
  let s := hfin.toFinset
  have hs : s.card = r := by
    have h := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := E) P
    rw [relativeDegree_eq_one (⊤ : Subgroup A), he, mul_one, Set.ncard_eq_toFinset_card _ hfin,
      ← IsGaloisGroup.card_eq_finrank (⊤ : Subgroup A) E FX,
      Subgroup.card_top, hcard] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h
  have hstab (Q : Place ℂ FX) (hQ : Q ∈ s) : Nat.card (stabilizer Q) = m := by
    rw [card_stab, Place.ramificationIdx_eq_of_restrict_eq (hfin.mem_toFinset.mp hQ), he]
  let f (Q : Place ℂ FX) : Sylow p A := if hQ : Q ∈ s then
    Sylow.ofCard (stabilizer Q) ((hstab Q hQ).trans hpow.symm) else Classical.arbitrary _
  by_contra! h
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hs] at h
  obtain ⟨S, -, hS⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (s := s) (fun Q _ => Finset.mem_univ _) h
  have hS' : Nat.card S = m := S.card_eq_multiplicity.trans hpow
  have hb := bound_stab hg S hm hS' (s.filter (fun Q => f Q = S)) (by
    intro Q hQ
    obtain ⟨hQ, heq⟩ := Finset.mem_filter.mp hQ
    rw [← heq, show f Q = _ from dite_eq_left hQ]
    rfl)
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ hS).trans hb)) hk

/-- Genus-five specialization. -/
theorem orbit_bound (hg : genus ℂ FX = 5) {p m k r : ℕ} [Fact p.Prime]
    (hcard : Nat.card A = r * m) (hm : 1 < m)
    (hpow : p ^ (Nat.card A).factorization p = m) (hk : 8 + 2 * m < (k + 1) * (m - 1))
    (P : Place ℂ FX) (he : Place.ramificationIdx E P = m) :
    r ≤ Nat.card (Sylow p A) * k := by
  exact orbit_bound_of_genus (b := 8) (by rw [hg]; norm_num) hcard hm hpow hk P he

end Paper60.SectionEight.Central80
