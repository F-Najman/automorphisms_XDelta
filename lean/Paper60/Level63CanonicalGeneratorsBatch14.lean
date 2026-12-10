import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_12 : ∀ i j, inSpan coefficients₁ 12 span1_12 i j := by
  have product_eq : ∀ i j l, product1_12 i j l = integralMul coefficients₁ (quadrics 12) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_12 12 span1_12 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_13 : ∀ i j, inSpan coefficients₁ 13 span1_13 i j := by
  have product_eq : ∀ i j l, product1_13 i j l = integralMul coefficients₁ (quadrics 13) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_13 13 span1_13 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_14 : ∀ i j, inSpan coefficients₁ 14 span1_14 i j := by
  have product_eq : ∀ i j l, product1_14 i j l = integralMul coefficients₁ (quadrics 14) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_14 14 span1_14 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
