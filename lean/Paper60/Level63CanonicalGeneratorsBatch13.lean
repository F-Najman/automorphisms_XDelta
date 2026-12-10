import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_9 : ∀ i j, inSpan coefficients₁ 9 span1_9 i j := by
  have product_eq : ∀ i j l, product1_9 i j l = integralMul coefficients₁ (quadrics 9) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_9 9 span1_9 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_10 : ∀ i j, inSpan coefficients₁ 10 span1_10 i j := by
  have product_eq : ∀ i j l, product1_10 i j l = integralMul coefficients₁ (quadrics 10) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_10 10 span1_10 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_11 : ∀ i j, inSpan coefficients₁ 11 span1_11 i j := by
  have product_eq : ∀ i j l, product1_11 i j l = integralMul coefficients₁ (quadrics 11) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_11 11 span1_11 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
