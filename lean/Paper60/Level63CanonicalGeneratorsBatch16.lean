import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_18 : ∀ i j, inSpan coefficients₁ 18 span1_18 i j := by
  have product_eq : ∀ i j l, product1_18 i j l = integralMul coefficients₁ (quadrics 18) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_18 18 span1_18 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_19 : ∀ i j, inSpan coefficients₁ 19 span1_19 i j := by
  have product_eq : ∀ i j l, product1_19 i j l = integralMul coefficients₁ (quadrics 19) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_19 19 span1_19 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_20 : ∀ i j, inSpan coefficients₁ 20 span1_20 i j := by
  have product_eq : ∀ i j l, product1_20 i j l = integralMul coefficients₁ (quadrics 20) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_20 20 span1_20 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
