import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_0 : ∀ i j, inSpan coefficients₁ 0 span1_0 i j := by
  have product_eq : ∀ i j l, product1_0 i j l = integralMul coefficients₁ (quadrics 0) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_0 0 span1_0 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_1 : ∀ i j, inSpan coefficients₁ 1 span1_1 i j := by
  have product_eq : ∀ i j l, product1_1 i j l = integralMul coefficients₁ (quadrics 1) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_1 1 span1_1 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_2 : ∀ i j, inSpan coefficients₁ 2 span1_2 i j := by
  have product_eq : ∀ i j l, product1_2 i j l = integralMul coefficients₁ (quadrics 2) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_2 2 span1_2 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
