import Paper60.Level63PencilSquareValues

/-! Explicit squares forcing even ramification over the three finite branch values. -/
namespace Paper60.Level63.SexticChart
open CanonicalQExpansion QuotientPencil MvPolynomial
noncomputable section

/-- Two independent square roots in the meromorphic function field. They force
even ramification at each of the three finite marked values. -/
theorem parameter_branch_squares (r : ℂ) (hr : r^2+12*r+144 = 0) :
    ∃ h₁ h₂ : CoverField,
      (parameter - algebraMap ℂ CoverField r) *
        (parameter - algebraMap ℂ CoverField (-12-r)) = h₁^2 ∧
      (parameter - algebraMap ℂ CoverField 20) *
        (parameter - algebraMap ℂ CoverField r) = h₂^2 := by
  letI : CharZero CoverField := charZero_of_injective_algebraMap (algebraMap ℂ CoverField).injective
  let a := ratioCoord 5 / ratioCoord 7
  let b := ratioCoord 6 / ratioCoord 8
  let v := ratioCoord 7 / ratioCoord 8
  let f := algebraMap ℂ CoverField
  let c := f r
  have hc : c^2+12*c+144 = 0 := by
    have hh := congrArg f hr
    simpa [c, map_ofNat] using hh
  have hL : denom a ≠ 0 := denom_ne_of_transcendental _ chartParameter_transcendental
  obtain ⟨hx, hb, hv⟩ := of_onCone ratioCoord ratioCoord_onCone (ratio_ne_zero 7) (ratio_ne_zero 8)
  change projectiveRatios ratioCoord 8 = coordinates a b v at hx
  let F := evalPair a b numeratorPair
  let G := evalPair a b denominatorPair
  let H := evalPair a b conjugatesPair
  let A := evalPair a b rootAPair
  let B := evalPair a b rootBPair
  have scale : (729 : CoverField)*(denom a)^4 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hL)
  have he (m : Fin 31 → ℤ × (Fin 6 → Fin 9)) :
      aeval (projectiveRatios ratioCoord 8) (form m) =
        (ratioCoord 8)⁻¹^6 * aeval ratioCoord (form m) := by
    have hy : projectiveRatios ratioCoord 8 = (ratioCoord 8)⁻¹ • ratioCoord := by
      funext i
      simp [projectiveRatios, div_eq_mul_inv, mul_comm]
    rw [hy]
    simp only [aeval_def, eval₂_eq_eval_map]
    exact ((form_homogeneous m).map _).eval_smul _ _
  have gne : G ≠ 0 := by
    change evalPair a b denominatorPair ≠ 0
    rw [← denominator_on_chart a b v hb hv, ← hx, he]
    exact mul_ne_zero scale (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (ratio_ne_zero _)))
      denominator_at_infty.1)
  have hp : parameter = F / G := by
    change value ratioCoord = evalPair a b numeratorPair / evalPair a b denominatorPair
    rw [← numerator_on_chart a b v hb hv, ← denominator_on_chart a b v hb hv,
      mul_div_mul_left _ _ scale]
    change value ratioCoord = value (coordinates a b v)
    rw [← hx, value_ratios _ _ (ratio_ne_zero _)]
  have he₁ : H^2 = F^2+12*F*G+144*G^2 := conjugate_square _ _ hb
  have he₂ : A^2-144*B^2 = (F-20*G)*F := root_constant _ _ hb
  have he₃ : 2*A*B-12*B^2 = -(F-20*G)*G := root_linear _ _ hb
  refine ⟨H/G, (A+c*B)/G, ?_, ?_⟩
  · rw [hp, map_sub, map_neg, map_ofNat]
    change (F/G-c)*(F/G-(-12-c)) = (H/G)^2
    field_simp [gne]
    linear_combination -he₁ - G^2*hc
  · rw [hp, map_ofNat]
    change (F/G-20)*(F/G-c) = ((A+c*B)/G)^2
    field_simp [gne]
    linear_combination -he₂ - c*he₃ - B^2*hc

end
end Paper60.Level63.SexticChart
