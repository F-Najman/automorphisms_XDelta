import Paper60.Level63QuotientAction
import Paper60.Level63SexticTowerCheck
import Paper60.Level63SexticChart

/-! Exact chart identities give the quotient action on the actual meromorphic field. -/

namespace Paper60.Level63.QuotientPencil

open TauCeti Matrix MvPolynomial CanonicalOrbit

noncomputable section

private theorem ratio_transcendental_of_linearIndependent {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 9 → L) (hx : LinearIndependent ℂ x) :
    Transcendental ℂ (x 5 / x 7) := by
  intro ha
  obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ L) _ ha
  have hs : c • x 7 = x 5 := by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ (hx.ne_zero 7)]
  have he : Fintype.linearCombination ℂ x (Pi.single 7 c) =
      Fintype.linearCombination ℂ x (Pi.single 5 1) := by
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using hs
  have h := congrFun (hx.fintypeLinearCombination_injective he) (5 : Fin 9)
  norm_num [Pi.single_apply] at h

private def ChartSemiInvariant : Prop :=
  ∀ (a b v : CoverField), Tower.linear a ≠ 0 →
    b^2 = Tower.bLinear a*b + Tower.bConstant a →
    Tower.linear a*v^3 = Tower.cubicLinear a*b + Tower.cubicConstant a →
    ∀ g i : Fin 2,
      aeval (Tower.unscaled a b v ᵥ* ((complexGenerator g : Matrix (Fin 9) (Fin 9) ℂ).map
        (algebraMap ℂ CoverField))) (form (sectionTerms i)) =
      algebraMap ℂ CoverField (multiplier g) * aeval (Tower.unscaled a b v) (form (sectionTerms i))

private theorem generatorInvariance_of_chart (h : ChartSemiInvariant) : GeneratorInvariance := by
  let : CharZero CoverField := charZero_of_injective_algebraMap (algebraMap ℂ CoverField).injective
  intro g x hx hi
  let a := x 5 / x 7
  let b := x 6 / x 8
  let v := x 7 / x 8
  let A := (complexGenerator g : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField)
  let y := projectiveRatios x 8
  have h7 : x 7 ≠ 0 := hi.ne_zero 7
  have h8 : x 8 ≠ 0 := hi.ne_zero 8
  obtain ⟨hy,hb,hv⟩ := SexticChart.of_onCone x hx h7 h8
  have ha : Tower.linear a ≠ 0 := SexticChart.denom_ne_of_transcendental a
    (ratio_transcendental_of_linearIndependent x hi)
  have hbb : b^2 = Tower.bLinear a*b + Tower.bConstant a := by
    unfold Tower.bLinear Tower.bConstant
    linear_combination hb
  have hvv : Tower.linear a * v^3 = Tower.cubicLinear a * b + Tower.cubicConstant a := by
    change SexticChart.denom a * v^3 = SexticChart.cubicNum a b at hv
    unfold Tower.linear Tower.cubicLinear Tower.cubicConstant
    unfold SexticChart.denom SexticChart.cubicNum at hv
    linear_combination hv
  have hy' : y = Tower.unscaled a b v := hy
  have e0 := h a b v ha hbb hvv g 0
  have e1 := h a b v ha hbb hvv g 1
  have hn : algebraMap ℂ CoverField (multiplier g) ≠ 0 :=
    (map_ne_zero _).mpr (multiplier_ne_zero g)
  have hval : value (y ᵥ* A) = value y := by
    rw [hy']
    change aeval (Tower.unscaled a b v ᵥ* A) (form (sectionTerms 0)) /
        aeval (Tower.unscaled a b v ᵥ* A) (form (sectionTerms 1)) =
      aeval (Tower.unscaled a b v) (form (sectionTerms 0)) /
        aeval (Tower.unscaled a b v) (form (sectionTerms 1))
    rw [e0, e1, mul_div_mul_left _ _ hn]
  have hscale : y = (x 8)⁻¹ • x := by
    funext j
    simp [y, projectiveRatios, div_eq_mul_inv, mul_comm]
  change value (x ᵥ* A) = value x
  calc
    value (x ᵥ* A) = value ((x 8)⁻¹ • (x ᵥ* A)) :=
      (homogeneous_ratio_scale _ _ (inv_ne_zero h8)).symm
    _ = value (y ᵥ* A) := by rw [hscale, Matrix.smul_vecMul]
    _ = value y := hval
    _ = value x := value_ratios x 8 h8

/-- The four exact substitutions give generator invariance on the actual generic point. -/
theorem generatorInvariance_of_exactChartChecks
    (h : ∀ g i : Fin 2, Tower.ExactChartCheck g i) : GeneratorInvariance :=
  generatorInvariance_of_chart fun a b v ha hb hv g i ↦
    Tower.semiInvariant_chart_of_check a b v ha hb hv g i (h g i)

/-- The same geometric assembly from exact vanishing of the six chart coefficients. -/
theorem generatorInvariance_of_chartDifference_zero
    (h : ∀ (a : CoverField) (g i : Fin 2),
      Tower.mapDifference a (algebraMap ℂ CoverField z) g i = 0) : GeneratorInvariance :=
  generatorInvariance_of_chart fun a b v ha hb hv g i ↦
    Tower.semiInvariant_chart_of_difference_zero a b v ha hb hv g i (h a g i)

/-- Exact chart checks give the degree, Galois property and automorphism count
of the explicit sextic pencil on the actual compact modular curve. -/
theorem parameter_quotient_of_exactChartChecks
    (h : ∀ g i : Fin 2, Tower.ExactChartCheck g i) :
    let T := IntermediateField.adjoin ℂ {parameter}
    Module.finrank T CoverField = 96 ∧ IsGalois T CoverField ∧
      Nat.card (CoverField ≃ₐ[T] CoverField) = 96 :=
  parameter_quotient_of_generatorInvariance (generatorInvariance_of_exactChartChecks h)

theorem parameter_quotient_of_chartDifference_zero
    (h : ∀ (a : CoverField) (g i : Fin 2),
      Tower.mapDifference a (algebraMap ℂ CoverField z) g i = 0) :
    let T := IntermediateField.adjoin ℂ {parameter}
    Module.finrank T CoverField = 96 ∧ IsGalois T CoverField ∧
      Nat.card (CoverField ≃ₐ[T] CoverField) = 96 :=
  parameter_quotient_of_generatorInvariance (generatorInvariance_of_chartDifference_zero h)

end
end Paper60.Level63.QuotientPencil
