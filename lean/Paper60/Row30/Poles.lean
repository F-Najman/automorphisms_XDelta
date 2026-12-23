import Paper60.Row30.PolesOrders
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Fiber
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count

/-! # A common divisor of degree eight at level 30

There are two cusps on X₀(30) with denominators 1 or 15 and each has two
preimages on the unramified double cover. The effective divisor twice the
sum of the four corresponding places bounds the poles of every ratio.
-/

namespace Paper60.Row30

open SectionEight.ThirtyCovers
open SectionEight.Thirty (Y)
open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry CongruenceSubgroup
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups BigOperators

noncomputable section

private abbrev H := gammaDelta 30 D
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 30)
private abbrev poleDenominators : Finset ℕ := {1, 15}

private abbrev poleBaseCusps : Type :=
  {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 30 C).1 : ℕ) ∈ poleDenominators}

/-- The upstairs cusps where the eta-form ratios can have poles. -/
abbrev poleCusps : Type :=
  {C : Γ.CuspOrbit // ((gamma0CuspOrbitEquiv 30 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ poleDenominators}

private theorem poleBaseCusps_card : Nat.card poleBaseCusps = 2 := by
  let B := {g : (30 : ℕ).divisors // (g.val : ℕ) ∈ poleDenominators}
  let T (g : (30 : ℕ).divisors) := (ZMod (Nat.gcd g.val (30 / g.val)))ˣ
  let E : poleBaseCusps ≃ Σ g : B, T g.val :=
    (Equiv.subtypeEquiv (gamma0CuspOrbitEquiv 30) (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv T (fun g => g.val ∈ poleDenominators))
  have chk : (∑ g : B, Nat.totient (Nat.gcd g.val.val (30 / g.val.val))) = 2 := by decide +kernel
  rw [Nat.card_congr E, Nat.card_sigma, ← chk]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : NeZero (Nat.gcd g.val.val (30 / g.val.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.val.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem cuspFiber_card (C : Γ₀.CuspOrbit) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 2 := by
  rw [Nat.card_congr (Subgroup.cuspOrbitFiberEquivCompactifiedFiber coverLe C)]
  exact lowerMap_card_fiber (ofCusp C)

private instance : Finite poleBaseCusps := by
  unfold poleBaseCusps
  infer_instance

private instance : Finite poleCusps := by
  unfold poleCusps
  infer_instance

theorem poleCusps_card : Nat.card poleCusps = 4 := by
  let E : (Σ C : poleBaseCusps, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃
      poleCusps := Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  let : Fintype poleBaseCusps := Fintype.ofFinite _
  rw [Nat.card_congr E.symm, Nat.card_sigma]
  simp_rw [cuspFiber_card]
  have hC : Fintype.card poleBaseCusps = 2 := by rw [← Nat.card_eq_fintype_card, poleBaseCusps_card]
  simp [hC]

private instance : Fintype poleCusps := Fintype.ofFinite _

/-- The finite set of points of the actual curve with possible poles. -/
def polePoints : Finset Y := by
  classical
  exact Finset.univ.image (fun C : poleCusps => ofCusp C.val)

theorem polePoints_card : polePoints.card = 4 := by
  classical
  unfold polePoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, poleCusps_card]

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Twice the sum of the four possible poles, as a divisor on the places. -/
def poles : Divisor ℂ (MeromorphicFunction Y) :=
  (2 : ℤ) • ∑ P ∈ polePoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint P

theorem poles_degree : Divisor.degree poles = 8 := by
  classical
  simp [poles, map_sum, Finset.sum_map, polePoints_card]

private theorem poles_coeff (x : Y) [Decidable (x ∈ polePoints)] :
    poles.coeff (MeromorphicFunction.place x) = if x ∈ polePoints then 2 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ polePoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ polePoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [poles, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint, hm]
  split <;> simp

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split <;> decide

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 30).cuspOrbitOfSL2Z s := by
  apply Subtype.ext
  rfl

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : CuspForm G30 2) (x : Y) :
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
    by_cases h : (30 : ℕ).gcd (s 1 0).natAbs ∈ poleDenominators
    · have hbad : ((gamma0CuspOrbitEquiv 30
          (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ poleDenominators := by
        simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
      have hm : ofCusp (H.cuspOrbitOfSL2Z s) ∈ polePoints := by
        exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩
      rw [poles_coeff, ite_eq_left hm]
      simpa [etaDenominatorOrder, h] using ho
    · exact le_trans (hnonpos _) (by simpa [etaDenominatorOrder, h] using ho)

/-- Dividing any weight-two cusp form by the first eta quotient gives a
function in the Riemann–Roch space of the same degree-eight divisor. -/
theorem ratio_mem (f : CuspForm G30 2) : ratio f ∈ riemannRochSpace poles := by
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
end Paper60.Row30
