import Paper60.OpenAILevel16Work.PolarCusp
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

open TauCeti.RiemannSurface TauCeti.AlgebraicGeometry WeilDivisor
open Paper60.OpenAILevel16Work.Model
noncomputable section

/-- A function on the compact curve with polar divisor bounded by 10[Q] is zero
if it vanishes to order at least 11 at another point. -/
theorem eq_zero_of_pole_le_ten_of_order_ge_eleven (f : F16curve) (Q P : X16) (hne : P ≠ Q)
    (hQ : (-10 : WithTop ℤ) ≤ MeromorphicFunction.order Q f)
    (hreg : ∀ R ≠ Q, 0 ≤ MeromorphicFunction.order R f)
    (hP : (11 : WithTop ℤ) ≤ MeromorphicFunction.order P f) :
    f = 0 := by
  let _ : CompactSpace X16 := DegreeTwo_DegreeTwo_CompactSpace16
  by_contra hf
  let u := Additive.ofMul (Units.mk0 f hf)
  let D := (MeromorphicFunction.orderSystem X16).principalDivisor u
  have hc (R : X16) : (coeff D R : WithTop ℤ) = MeromorphicFunction.order R f :=
    MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u R
  let E := D + (10 : ℤ) • ofPoint Q - (11 : ℤ) • ofPoint P
  have hnonneg (R : X16) : 0 ≤ coeff E R := by
    simp only [E, coeff_sub, coeff_add, coeff_zsmul]
    by_cases hRP : R = P
    · subst R
      simp only [coeff_ofPoint_of_ne hne, coeff_ofPoint_self, mul_zero, add_zero, mul_one]
      rw [← hc] at hP
      have hh : (11 : ℤ) ≤ coeff D P := WithTop.coe_le_coe.mp hP
      omega
    · by_cases hRQ : R = Q
      · subst R
        simp only [coeff_ofPoint_of_ne hRP, coeff_ofPoint_self, mul_zero, sub_zero, mul_one]
        rw [← hc] at hQ
        have hh : (-10 : ℤ) ≤ coeff D Q := WithTop.coe_le_coe.mp hQ
        omega
      · simp only [coeff_ofPoint_of_ne hRP, coeff_ofPoint_of_ne hRQ, mul_zero, add_zero, sub_zero]
        have hh := hreg R hRQ
        rw [← hc] at hh
        exact WithTop.coe_le_coe.mp hh
  have hd : 0 ≤ degree E := by
    rw [degree_apply]
    exact Finset.sum_nonneg fun R _ ↦ hnonneg R
  norm_num [E, D, MeromorphicFunction.degree_principalDivisor, map_zsmul] at hd

#print axioms eq_zero_of_pole_le_ten_of_order_ge_eleven

open CongruenceSubgroup Subgroup.CompactifiedQuotient
open Paper60.IndependentWork.X16Hyperelliptic
open scoped MatrixGroups

private theorem quintic_difference_order (P : X16) (f g : F16curve) (a b : ℤ)
    (ha : a ≤ 0) (hf : (a : WithTop ℤ) ≤ MeromorphicFunction.order P f)
    (hg : (b : WithTop ℤ) ≤ MeromorphicFunction.order P g) :
    (min (2 * b) (5 * a) : ℤ) ≤ MeromorphicFunction.order P (g ^ 2 - f16 f) := by
  let v : AddValuation F16curve (WithTop ℤ) := MeromorphicFunction.order P
  change (a : WithTop ℤ) ≤ v f at hf
  change (b : WithTop ℤ) ≤ v g at hg
  change ((min (2 * b) (5 * a) : ℤ) : WithTop ℤ) ≤ v (g ^ 2 - f16 f)
  have hff : ((2 * a : ℤ) : WithTop ℤ) ≤ v (f ^ 2) := by
    rw [sq, v.map_mul, two_mul, WithTop.coe_add]
    exact add_le_add hf hf
  have hgg : ((2 * b : ℤ) : WithTop ℤ) ≤ v (g ^ 2) := by
    rw [sq, v.map_mul, two_mul, WithTop.coe_add]
    exact add_le_add hg hg
  have ha₀ : ((2 * a : ℤ) : WithTop ℤ) ≤ 0 := by
    exact_mod_cast (show 2 * a ≤ 0 by omega)
  have hfa : ((2 * a : ℤ) : WithTop ℤ) ≤ v f :=
    (WithTop.coe_le_coe.mpr (show 2 * a ≤ a by omega)).trans hf
  have hc : ((2 * a : ℤ) : WithTop ℤ) ≤ v (2 * f) := by
    simpa only [two_mul] using v.map_le_add (x := f) (y := f) hfa hfa
  have h₁ : ((2 * a : ℤ) : WithTop ℤ) ≤ v (f ^ 2 + 1) :=
    v.map_le_add (x := f ^ 2) (y := 1) hff (by rw [v.map_one]; exact ha₀)
  have h₂ : ((2 * a : ℤ) : WithTop ℤ) ≤ v (f ^ 2 + 2 * f - 1) :=
    v.map_le_sub (x := f ^ 2 + 2 * f) (y := 1)
      (v.map_le_add hff hc) (by rw [v.map_one]; exact ha₀)
  have hF : ((5 * a : ℤ) : WithTop ℤ) ≤ v (f16 f) := by
    unfold f16
    rw [v.map_mul, v.map_mul,
      show (5 * a : ℤ) = a + 2 * a + 2 * a by omega, WithTop.coe_add, WithTop.coe_add]
    exact add_le_add (add_le_add hf h₁) h₂
  have hmin₁ : ((min (2 * b) (5 * a) : ℤ) : WithTop ℤ) ≤ v (g ^ 2) :=
    (WithTop.coe_le_coe.mpr (min_le_left (2 * b) (5 * a))).trans hgg
  have hmin₂ : ((min (2 * b) (5 * a) : ℤ) : WithTop ℤ) ≤ v (f16 f) :=
    (WithTop.coe_le_coe.mpr (min_le_right (2 * b) (5 * a))).trans hF
  exact v.map_le_sub hmin₁ hmin₂

set_option maxHeartbeats 800000 in
/-- On X₁(16), order at least 11 at any point distinct from the polar cusp
suffices to prove the quintic relation for the descended coordinates. -/
theorem quintic_eq_of_order_ge_eleven {f g : F16curve} (hf : Extends16 f x16)
    (hg : Extends16 g y16) {P : X16} (hne : P ≠ polarCusp)
    (hP : (11 : WithTop ℤ) ≤ MeromorphicFunction.order P (g ^ 2 - f16 f)) :
    g ^ 2 = f16 f := by
  have hy_reg {R : X16} (hR : R ≠ polarCusp) : 0 ≤ MeromorphicFunction.order R g := by
    cases R with
    | ofQuotient r =>
      induction r using Quotient.inductionOn with
      | _ τ => exact Genus16_CompactCoordinateInteriorOrders16 (f := g) (h := y16) hg τ
    | ofCusp c =>
      obtain ⟨γ, hγ⟩ := (Gamma1 16).cuspOrbitOfSL2Z_surjective c
      subst c
      let γ₀ : SL(2, ℤ) := ⟨!![3, 1; 8, 3], by decide⟩
      have h₀ : ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ₀) = polarCusp := rfl
      have hneγ : (Gamma1 16).cuspOrbitOfSL2Z γ ≠ (Gamma1 16).cuspOrbitOfSL2Z γ₀ :=
        fun h ↦ hR ((congrArg ofCusp h).trans h₀)
      exact (Genus16_CompactCoordinatesOrdersAwayFromPolarCusp16 hf hg γ₀ (by decide)
        (by decide) γ hneγ).2
  apply sub_eq_zero.mp
  apply eq_zero_of_pole_le_ten_of_order_ge_eleven _ _ _ hne _ _ hP
  · simpa using quintic_difference_order polarCusp f g (-2) (-5) (by decide)
      (le_of_eq (x_order_polarCusp hf).symm) (le_of_eq (y_order_polarCusp hg).symm)
  · intro R hR
    simpa using quintic_difference_order R f g 0 0 (by decide)
      (x_order_nonneg_away_from_polarCusp hf hR) (hy_reg hR)

#print axioms quintic_eq_of_order_ge_eleven
