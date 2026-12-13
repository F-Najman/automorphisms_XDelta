import Paper60.Yang37Principal
import Paper60.Yang37Five
import Paper60.Yang37RiemannRoch
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-! # Remark 9.3 on the compact analytic curve

The two eta relations and Riemann–Roch in genus four determine the order
without a presentation theorem for all cuspidal divisor classes.
-/

noncomputable section
namespace Paper60.Yang37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open TauCeti.AlgebraicGeometry WeilDivisor
open Descent ClaudeWork.DescentModular

attribute [local instance] compact

-- Use only the unramified cover and the genus of X₀(37).
private theorem genus_four : analyticGenus (X delta37) = 4 := by
  let _ := (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let _ := Level37.forgetful.finiteCWType_codomain
  have h := riemannHurwitz Level37.forgetful
  rw [(ramificationDegree_eq_zero_iff Level37.forgetful).mpr Level37.forgetful_unramified,
    Level37.forgetful_degree] at h
  have hY : (RiemannSurface.genus (Analytic.Curve Level37.G) : ℤ) = 2 := by
    exact_mod_cast gammaDelta37_genus
  rw [hY] at h
  apply analyticGenus_eq_genus.trans
  change RiemannSurface.genus (Analytic.Curve Level37.H) = 4
  omega

/-- Neither 3 nor 7 kills the first difference over infinity. -/
theorem exclude_small :
    let a := (orderSystem (X delta37)).divisorClass (markedDifference .infinity false)
    ¬ ((3 : ℕ) • a = 0 ∨ (7 : ℕ) • a = 0) := by
  intro a h
  obtain ⟨hpq,hpr,hqr⟩ := downstairs_distinct .infinity
  obtain ⟨F,hF,he,hi⟩ := five_principal_divisors _ _ _ hpq hpr hqr
    (target_principal .relation) h
  exact five_orders_impossible genus_four _ _ F hF he hi

theorem infinity_order :
    addOrderOf ((orderSystem (X delta37)).divisorClass (markedDifference .infinity false)) = 21 := by
  have hu := target_principal .bound
  rw [targetDivisor, map_nsmul] at hu
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul hu
  intro p hp hd
  have hdiv : 21 / p = 3 ∨ 21 / p = 7 := by
    have := Nat.le_of_dvd (by decide : 0 < 21) hd
    interval_cases p <;> first | decide | revert hp hd; decide
  intro h
  apply exclude_small
  rcases hdiv with e|e
  · exact .inl (e ▸ h)
  · exact .inr (e ▸ h)

theorem fourier_order :
    addOrderOf ((orderSystem (X (NormalizerLean.pmOne 37))).divisorClass fourierDifference) = 21 := by
  unfold fourierDifference
  rw [← cuspidal_order, infinity_order]
  intro z
  rw [markedDifference, coeff_sub, coeff_ofPoint_of_ne, coeff_ofPoint_of_ne, sub_zero]
  all_goals intro he; cases he

/-- The comparison needed in the original Yang-lattice approach holds for
every multiple of this particular divisor. -/
theorem principal_iff (n : ℕ) :
    (orderSystem (X (NormalizerLean.pmOne 37))).divisorClass (n • fourierDifference) = 0 ↔
      rowCoordinates .infinity (n • fourierDifference) ∈ principal := by
  rw [map_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, fourier_order, map_nsmul,
    show rowCoordinates .infinity fourierDifference = difference false from
      pullback_coordinates .infinity false]
  refine ⟨?_, lower false n⟩
  rintro ⟨k,rfl⟩
  rw [mul_comm, mul_smul]
  exact principal.nsmul_mem (upper false) k

theorem principalComparison : PrincipalComparison := fun n _ ↦ principal_iff n

/-- Remark 9.3. Every nonbase point over zero has difference of exact order 21
from the standard zero cusp in the analytic divisor class group. -/
theorem remark93 (x : X delta37) (hx : Level37.forgetful x = baseCusp ⊤ .zero)
    (hne : x ≠ baseCusp delta37 .zero) :
    addOrderOf ((orderSystem (X delta37)).divisorClass
      (ofPoint x - ofPoint (baseCusp delta37 .zero))) = 21 := by
  obtain ⟨b,hb⟩ := downstairs_difference .zero x hx hne
  rw [hb, reduction_to_fourier, fourier_order]

/-- The order is independent of the choice of base point in either of the
two fibres over the cusps of X₀(37). -/
theorem fibre_pair_order (s : Side) (x y : X delta37)
    (hx : Level37.forgetful x = baseCusp ⊤ s) (hy : Level37.forgetful y = baseCusp ⊤ s)
    (hne : x ≠ y) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (ofPoint x - ofPoint y)) = 21 := by
  obtain ⟨i, rfl⟩ : ∃ i : I, y = downstairs s i := by
    rcases (downstairs_fibre s y).mp hy with h | h | h <;> exact ⟨_,h⟩
  let u := deck delta37 (projectiveDiamondLift s i)
  have hu : u (baseCusp delta37 s) = downstairs s i := deck_baseCusp _ _ _
  have hx' : Level37.forgetful (u.symm x) = baseCusp ⊤ s := by
    have hover : Level37.forgetful (u (u.symm x)) = Level37.forgetful (u.symm x) :=
      deck_over (le_top : delta37 ≤ ⊤) (projectiveDiamondLift s i) _
    rw [← hover, u.apply_symm_apply, hx]
  have hne' : u.symm x ≠ baseCusp delta37 s := by
    intro he
    exact hne (by rw [← hu, ← he, u.apply_symm_apply])
  rw [← hu, point_difference_order u.symm, u.symm_apply_apply]
  obtain ⟨b,hb⟩ := downstairs_difference s _ hx' hne'
  rw [hb]
  cases s with
  | zero => rw [reduction_to_fourier, fourier_order]
  | infinity =>
    unfold markedDifference
    rw [point_difference_order (frickeAut delta37), fricke_marked, fricke_marked]
    exact (reduction_to_fourier b).trans fourier_order

end Paper60.Yang37
