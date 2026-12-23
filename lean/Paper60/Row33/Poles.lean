import Paper60.Row33.PolesOrders
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Fiber
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count

/-! # A common divisor of degree eight at level 33

Each of the four cusps of X₀(33) has two preimages. At these eight cusps
the middle eta product vanishes to order two, so dividing a weight-two
cusp form by it gives at worst simple poles.
-/

namespace Paper60.Row33

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry CongruenceSubgroup
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups BigOperators

noncomputable section

private abbrev H := gammaDelta 33 D
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 33)
private theorem baseCusps_card : Nat.card Γ₀.CuspOrbit = 4 := by
  have chk : (∑ g : (33 : ℕ).divisors, Nat.totient (Nat.gcd g.val (33 / g.val))) = 4 := by
    decide +kernel
  rw [Nat.card_congr (gamma0CuspOrbitEquiv 33), Nat.card_sigma, ← chk]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : NeZero (Nat.gcd g.val (33 / g.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem cuspFiber_card (C : Γ₀.CuspOrbit) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 2 := by
  rw [Nat.card_congr (Subgroup.cuspOrbitFiberEquivCompactifiedFiber coverLe C)]
  exact lowerMap_card_fiber (ofCusp C)

theorem poleCusps_card : Nat.card Γ.CuspOrbit = 8 := by
  let E := Equiv.sigmaFiberEquiv (Subgroup.cuspOrbitMap coverLe)
  let : Fintype Γ₀.CuspOrbit := Fintype.ofFinite _
  rw [Nat.card_congr E.symm, Nat.card_sigma]
  simp_rw [cuspFiber_card]
  have hC : Fintype.card Γ₀.CuspOrbit = 4 := by rw [← Nat.card_eq_fintype_card, baseCusps_card]
  simp [hC]

private instance : Fintype Γ.CuspOrbit := Fintype.ofFinite _

/-- The finite set of points of the actual curve with possible poles. -/
def polePoints : Finset Y := by
  classical
  exact Finset.univ.image (fun C : Γ.CuspOrbit => ofCusp C)

theorem polePoints_card : polePoints.card = 8 := by
  classical
  unfold polePoints
  rw [Finset.card_image_of_injective _ (fun C D h => ofCusp.inj h),
    Finset.card_univ, ← Nat.card_eq_fintype_card, poleCusps_card]

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The sum of the eight possible poles, as a divisor on the places. -/
def poles : Divisor ℂ (MeromorphicFunction Y) :=
  ∑ P ∈ polePoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint P

theorem poles_degree : Divisor.degree poles = 8 := by
  classical
  simp [poles, map_sum, Finset.sum_map, polePoints_card]

private theorem poles_coeff (x : Y) [Decidable (x ∈ polePoints)] :
    poles.coeff (MeromorphicFunction.place x) = if x ∈ polePoints then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ polePoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ polePoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [poles, WeilDivisor.coeff_sum_ofPoint, hm]

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split <;> decide

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : CuspForm G33 2) (x : Y) :
    ((-poles.coeff (MeromorphicFunction.place x) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order x (ratio f) := by
  classical
  have hnonpos (y : Y) :
      ((-poles.coeff (MeromorphicFunction.place y) : ℤ) : WithTop ℤ) ≤ 0 := by
    exact_mod_cast neg_nonpos.mpr (WeilDivisor.coeff_nonneg poles_nonneg _)
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h τ =>
      exact le_trans (hnonpos _) (MeromorphicFunction.order_nonneg_iff.mpr (by simp))
  | ofCusp C =>
    obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    have ho := ratio_order_cuspOrbitOfSL2Z f s
    have hm : ofCusp (H.cuspOrbitOfSL2Z s) ∈ polePoints := by
      exact Finset.mem_image.mpr ⟨H.cuspOrbitOfSL2Z s, Finset.mem_univ _, rfl⟩
    rw [poles_coeff, ite_eq_left hm]
    norm_num at ho ⊢
    exact ho

/-- Dividing any weight-two cusp form by the middle eta product gives a
function in the Riemann–Roch space of the same degree-eight divisor. -/
theorem ratio_mem (f : CuspForm G33 2) : ratio f ∈ riemannRochSpace poles := by
  by_cases hf : ratio f = 0
  · rw [hf]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hf).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change -poles.coeff (MeromorphicFunction.place x) ≤ (MeromorphicFunction.place x).ord (ratio f)
  rw [← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hf]
  exact ratio_order_ge f x

end
end Paper60.Row33
