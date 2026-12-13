import Paper60.Yang37Picard

/-! # Support of the Fourier divisor in Remark 9.3

The two marked fibres exhaust the support. We compute the coefficients at all
eighteen cusps above infinity, including the row omitted in the Yang lattice.
-/

namespace Paper60.Yang37

open TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open ClaudeWork.DescentModular Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane

set_option autoImplicit false

private theorem upstairs_of_fibre (s : Side)
    (x : Analytic.Curve (gammaDelta 37 (NormalizerLean.pmOne 37)))
    (hx : Level37.forgetful (forget pmOne_le_delta37 x) = baseCusp ⊤ s) :
    ∃ i : I, x = upstairs s i := by
  have hlift (j : I) (hj : forget pmOne_le_delta37 x = downstairs s j) :
      ∃ i : I, x = upstairs s i := by
    have hm := ((forget pmOne_le_delta37).finite_fiber (downstairs s j)).mem_toFinset.mpr
      (show x ∈ (forget pmOne_le_delta37) ⁻¹' {downstairs s j} from hj)
    rw [marked_fibre, orbitPoints, Finset.mem_map] at hm
    obtain ⟨i, _, hi⟩ := hm
    exact ⟨i, hi.symm⟩
  rcases (downstairs_fibre s _).mp hx with h | h | h <;> exact hlift _ h

/-- Every point is interior, lies above infinity with one of the signed labels,
or admits a cusp representative with denominator prime to 37. -/
theorem cusp_dichotomy (x : Analytic.Curve (gammaDelta 37 (NormalizerLean.pmOne 37))) :
    (∃ τ : ℍ, x = ofQuotient (Quotient.mk _ τ)) ∨
    (∃ i : I, x = upstairs .infinity i) ∨
    ∃ γ : SL(2, ℤ), ¬ (37 : ℤ) ∣ γ 1 0 ∧
      x = ofCusp ((gammaDelta 37 (NormalizerLean.pmOne 37)).cuspOrbitOfSL2Z γ) := by
  cases x with
  | ofQuotient q =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep q
    exact .inl ⟨τ, rfl⟩
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (gammaDelta 37 (NormalizerLean.pmOne 37)).cuspOrbitOfSL2Z_surjective C
    right
    by_cases h : (37 : ℤ) ∣ γ 1 0
    · left
      apply upstairs_of_fibre
      change ofCusp ((gammaDelta 37 ⊤).cuspOrbitOfSL2Z γ) = ofCusp _
      apply congrArg ofCusp
      have hγ : γ ∈ Level37.G := by
        rw [Level37.G_eq]
        exact CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr h)
      refine (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr ⟨γ, hγ, ?_⟩
      rw [inv_mul_cancel]
      rfl
    · exact .inr ⟨γ, h, rfl⟩

/-- The two signed orbits have coefficients +1 and −1, respectively. -/
theorem fourier_coeff (i : I) :
    WeilDivisor.coeff fourierDifference (upstairs .infinity i) =
      (if orbit 2 (g i) then 1 else 0) - (if orbit 1 (g i) then 1 else 0) := by
  classical
  rw [fourierDifference, pullback_difference, coeff_sub, coeff_sum_ofPoint, coeff_sum_ofPoint]
  simp only [orbitPoints, Finset.mem_map_mk, orbitIndices, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rfl

/-- The Fourier divisor vanishes off the fibre above infinity. -/
theorem fourier_coeff_else (x : Analytic.Curve (gammaDelta 37 (NormalizerLean.pmOne 37)))
    (hx : ∀ i : I, x ≠ upstairs .infinity i) : WeilDivisor.coeff fourierDifference x = 0 := by
  classical
  have h (j : I) : x ∉ orbitPoints .infinity j := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
    exact hx i hi.symm
  rw [fourierDifference, pullback_difference, coeff_sub, coeff_sum_ofPoint, coeff_sum_ofPoint,
    ite_eq_right (h _), ite_eq_right (h _), sub_zero]

end Paper60.Yang37
