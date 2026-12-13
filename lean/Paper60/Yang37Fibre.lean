import Paper60.Yang37FibreLabels
import Paper60.ClaudeWork.DescentModular
import NormalizerDelta.Gamma1Count
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Basic

/-! # The marked cusp fibres in Remark 9.3

For the compact analytic map from X₁(37) to the quotient by Δ = ⟨8⟩, both families
of signed cusps have six distinct lifts per fibre. The degree bound excludes other
lifts and ramification. We compute the actual Weil divisor pullbacks in both families.
-/

namespace Paper60.Yang37

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open Paper60.ClaudeWork.DescentModular
open Matrix.SpecialLinearGroup CongruenceSubgroup

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance compact (D : Subgroup (ZMod 37)ˣ) : CompactSpace (Analytic.Curve (gammaDelta 37 D)) :=
  (gammaDelta 37 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The projective index is 6, since the two indices in Γ₀ are 18 and 3. -/
theorem degree_forget37 : degree (forget pmOne_le_delta37) = 6 := by
  let := isFiniteRelIndex pmOne_le_delta37
  rw [show ⇑(forget pmOne_le_delta37) =
    Subgroup.compactifiedQuotientMap (projectiveGroup_mono pmOne_le_delta37) from rfl,
    Subgroup.degree_compactifiedQuotientMap]
  let H := gammaDelta 37 (NormalizerLean.pmOne 37)
  have hc : H.withCenter = H :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
      ((neg_one_mem_gammaDelta_iff _ _).mpr (Subgroup.mem_zpowers _)))
  have hi : H.index = 684 := by
    rw [← Subgroup.relIndex_mul_index (gammaDelta_le_gamma0 37 (NormalizerLean.pmOne 37)),
      Subgroup.relIndex, Level37.gammaDelta_subgroupOf,
      Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 37) from
        Gamma0Map_toHomUnits_surjective (N := 37)), NormalizerLean.index_pmOne (by decide),
      Gamma0_prime_index 37 (by decide)]
    decide
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [hc, hi] at hh
  have hg := Level37.H.relIndex_map_sl2zToPSL2R
  rw [Level37.H_withCenter, Level37.H_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex (Analytic.projectiveGroup H) Level37.HR
    psl2zToPSL2R.range (projectiveGroup_mono pmOne_le_delta37)
    Level37.H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  change (Analytic.projectiveGroup H).relIndex Level37.HR = 6
  omega

@[simp] theorem forget_upstairs (s : Side) (i : I) :
    forget pmOne_le_delta37 (upstairs s i) = downstairs s i := rfl

/-- All signed representatives in the coset of the numerator or denominator of `i`. -/
def orbitIndices (i : I) : Finset I := Finset.univ.filter fun j => orbit (g i) (g j)

theorem card_orbitIndices : ∀ i : I, (orbitIndices i).card = 6 := by decide +kernel

/-- The six cusps in the orbit, without repetitions. -/
def orbitPoints (s : Side) (i : I) :=
  (orbitIndices i).map ⟨upstairs s, upstairs_injective s⟩

theorem card_orbitPoints (s : Side) (i : I) : (orbitPoints s i).card = 6 := by
  rw [orbitPoints, Finset.card_map, card_orbitIndices]

theorem marked_fibre (s : Side) (i : I) :
    ((forget pmOne_le_delta37).finite_fiber (downstairs s i)).toFinset = orbitPoints s i := by
  have hcount := card_fiber_add_sum_localMultiplicity_sub_one
    (forget pmOne_le_delta37) (downstairs s i)
  rw [degree_forget37] at hcount
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    rw [Set.Finite.mem_toFinset]
    change forget pmOne_le_delta37 (upstairs s j) = downstairs s i
    rw [forget_upstairs]
    exact (downstairs_eq_of_orbit s i j (Finset.mem_filter.mp hj).2).symm
  · rw [card_orbitPoints]
    exact Nat.le.intro hcount

theorem marked_multiplicity (s : Side) (i : I) :
    ∀ x, forget pmOne_le_delta37 x = downstairs s i →
      localMultiplicity (forget pmOne_le_delta37) x = 1 := by
  rw [← FiniteHolomorphicMap.notMem_branchValues_iff, ← FiniteHolomorphicMap.card_fiber_eq_degree_iff,
    marked_fibre, card_orbitPoints, degree_forget37]

theorem pullback_marked (s : Side) (i : I) :
    divisorPullback (forget pmOne_le_delta37) (WeilDivisor.ofPoint (downstairs s i)) =
      ∑ x ∈ orbitPoints s i, WeilDivisor.ofPoint x := by
  rw [divisorPullback_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, marked_fibre]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← marked_fibre, Set.Finite.mem_toFinset] at hx
  rw [marked_multiplicity s i x hx, Nat.cast_one, one_smul]

/-- For `.infinity` these are the chosen points for the rows `(1,0)` and
`(37,2),...,(37,18)`. The first point on the marked side, `(37,1)`, is deleted.
For `.zero` we exchange the two families. -/
def rowPoint (s : Side) (i : I) := if i = 0 then upstairs s.other 0 else upstairs s i

theorem rowPoint_mem_orbit (s : Side) (i j : I) :
    rowPoint s j ∈ orbitPoints s i ↔ orbit (g i) (numerator j) = true := by
  by_cases hj : j = 0
  · subst j
    have hz : ∀ i : I, orbit (g i) (numerator 0) = false := by decide +kernel
    simp [rowPoint, orbitPoints, upstairs_disjoint, hz]
  · have hjn : numerator j = g j := by simp [numerator, g, hj]
    rw [rowPoint, ite_eq_right hj, orbitPoints, Finset.mem_map_mk, orbitIndices, Finset.mem_filter,
      hjn, and_iff_right (Finset.mem_univ _)]

/-- Evaluation of a divisor at the retained representatives. No descent of
this evaluation to divisor classes is asserted. -/
def rowCoordinates (s : Side) :
    WeilDivisor (Analytic.Curve (gammaDelta 37 (NormalizerLean.pmOne 37))) →+ V where
  toFun D i := WeilDivisor.coeff D (rowPoint s i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Turn the two choices of nonidentity coset into zero-based indices for 2 and 4. -/
def otherIndex (b : Bool) : I := if b then 3 else 1

/-- The two marked point differences downstairs. -/
def markedDifference (s : Side) (b : Bool) :=
  WeilDivisor.ofPoint (downstairs s (otherIndex b)) - WeilDivisor.ofPoint (downstairs s 0)

theorem pullback_difference (s : Side) (b : Bool) :
    divisorPullback (forget pmOne_le_delta37) (markedDifference s b) =
      (∑ x ∈ orbitPoints s (otherIndex b), WeilDivisor.ofPoint x) -
      ∑ x ∈ orbitPoints s 0, WeilDivisor.ofPoint x := by
  rw [markedDifference, map_sub, pullback_marked, pullback_marked]

/-- The actual marked difference pulls back to the vector in the finite calculation.
The input to this equality is a Weil divisor on the compact intermediate curve. -/
theorem pullback_coordinates (s : Side) (b : Bool) :
    rowCoordinates s (divisorPullback (forget pmOne_le_delta37) (markedDifference s b)) =
      difference b := by
  classical
  ext j
  change WeilDivisor.coeff (divisorPullback (forget pmOne_le_delta37) (markedDifference s b))
    (rowPoint s j) = difference b j
  rw [pullback_difference, WeilDivisor.coeff_sub, WeilDivisor.coeff_sum_ofPoint,
    WeilDivisor.coeff_sum_ofPoint]
  simp only [rowPoint_mem_orbit]
  cases b <;> rfl

/-- Exact order after taking the explicit lattice quotient of the divisor coordinates.
A comparison of principal divisors with the lattice is needed to deduce a Picard order. -/
theorem pullback_coordinate_order (s : Side) (b : Bool) :
    addOrderOf (QuotientAddGroup.mk' principal
      (rowCoordinates s (divisorPullback (forget pmOne_le_delta37) (markedDifference s b)))) =
        21 := by
  rw [pullback_coordinates, order_in_Yang_quotient]

end
end Paper60.Yang37
