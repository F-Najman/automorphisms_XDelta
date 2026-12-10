import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_15 : ∀ i j, inSpan coefficients₁ 15 span1_15 i j := by
  have product_eq : ∀ i j l, product1_15 i j l = integralMul coefficients₁ (quadrics 15) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_15 15 span1_15 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_16 : ∀ i j, inSpan coefficients₁ 16 span1_16 i j := by
  have product_eq : ∀ i j l, product1_16 i j l = integralMul coefficients₁ (quadrics 16) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_16 16 span1_16 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_17 : ∀ i j, inSpan coefficients₁ 17 span1_17 i j := by
  have product_eq : ∀ i j l, product1_17 i j l = integralMul coefficients₁ (quadrics 17) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_17 17 span1_17 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
