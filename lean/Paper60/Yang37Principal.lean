import Paper60.Yang37Growth

/-! # Two principal divisors on the intermediate level-37 curve

The eta-product estimates give a lower bound at every point of the compact
curve X₁(37). Both divisors have degree zero, so the bound is sharp everywhere.
The elliptic stabilizers then give the relations on the intermediate curve.
-/

noncomputable section
namespace Paper60.Yang37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open TauCeti.AlgebraicGeometry WeilDivisor
open Subgroup.CompactifiedQuotient Descent ClaudeWork.DescentModular
open scoped UpperHalfPlane OnePoint

attribute [local instance] compact
local notation "D" => NormalizerLean.pmOne 37

variable (t : UnitType)

theorem etaUnit_order_bound (f : K D)
    (hf : ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (etaUnit t τ : OnePoint ℂ))
    (x : X D) : (coeff (liftedDivisor t) x : WithTop ℤ) ≤ order x f := by
  by_cases hx : ∃ i : I, x = upstairs .infinity i
  · obtain ⟨i,rfl⟩ := hx
    exact order_of_growth hf (etaUnit_invariant t) i _ (etaUnit_marked_growth t i)
  rw [liftedDivisor_off t x (not_exists.mp hx), WithTop.coe_zero]
  rcases cusp_dichotomy x with ⟨τ,rfl⟩ | he | ⟨γ,hc,rfl⟩
  · exact order_nonneg_iff.mpr (by rw [hf]; exact OnePoint.coe_ne_infty _)
  · exact (hx he).elim
  · exact order_of_bounded hf (etaUnit_invariant t) γ (etaUnit_bounded t γ hc)

theorem liftedDivisor_degree : WeilDivisor.degree (liftedDivisor t) = 0 := by
  rw [liftedDivisor, degree_divisorPullback]
  cases t <;> simp [targetDivisor, markedDifference, degree_ofPoint]

/-- The asserted divisors are realized by the two actual meromorphic functions. -/
theorem etaUnit_divisor :
    ∃ v : Additive (K D)ˣ, (∀ τ : ℍ, (v.toMul : K D) (ofQuotient (Quotient.mk _ τ)) =
      (etaUnit t τ : OnePoint ℂ)) ∧ (orderSystem (X D)).principalDivisor v = liftedDivisor t := by
  obtain ⟨f,hf0,hf⟩ := etaUnit_exists t
  let v : Additive (K D)ˣ := Additive.ofMul (Units.mk0 f hf0)
  refine ⟨v,hf,sub_eq_zero.mp (WeilDivisor.eq_zero_of_degree_eq_zero ?_ ?_)⟩
  · apply (WeilDivisor.nonneg_iff _).mpr
    intro x
    rw [coeff_sub, sub_nonneg]
    apply WithTop.coe_le_coe.mp
    rw [coe_coeff_principalDivisor_orderSystem]
    exact etaUnit_order_bound t f hf x
  · rw [map_sub, degree_principalDivisor, liftedDivisor_degree, sub_zero]

/-- The two principal relations descend through the degree-six pullback. -/
theorem target_principal :
    (orderSystem (X delta37)).divisorClass (targetDivisor t) = 0 := by
  have hc : ∀ z : ℍ, coeff (targetDivisor t) (ofQuotient (Quotient.mk'' z)) = 0 := by
    intro z
    have hz (b : Bool) : coeff (markedDifference .infinity b)
        (ofQuotient (Quotient.mk'' z)) = 0 := by
      rw [markedDifference, coeff_sub, coeff_ofPoint_of_ne, coeff_ofPoint_of_ne, sub_zero]
      all_goals intro he; cases he
    cases t <;> simp only [targetDivisor, coeff_nsmul, coeff_sub, hz, mul_zero, sub_zero]
  apply (cuspidal_class_zero_iff _ hc).mp
  obtain ⟨v,_,hv⟩ := etaUnit_divisor t
  exact (orderSystem (X D)).divisorClass_eq_zero_iff.mpr ⟨v,hv⟩

theorem order_dvd_twenty_one (b : Bool) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (markedDifference .zero b)) ∣ 21 := by
  rw [reduction_to_fourier, fourierDifference]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [← map_nsmul, ← map_nsmul]
  obtain ⟨v,_,hv⟩ := etaUnit_divisor .bound
  exact (orderSystem (X D)).divisorClass_eq_zero_iff.mpr ⟨v,hv⟩

end Paper60.Yang37
