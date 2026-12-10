import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_3 : ∀ i j, inSpan coefficients₁ 3 span1_3 i j := by
  have product_eq : ∀ i j l, product1_3 i j l = integralMul coefficients₁ (quadrics 3) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_3 3 span1_3 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_4 : ∀ i j, inSpan coefficients₁ 4 span1_4 i j := by
  have product_eq : ∀ i j l, product1_4 i j l = integralMul coefficients₁ (quadrics 4) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_4 4 span1_4 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_5 : ∀ i j, inSpan coefficients₁ 5 span1_5 i j := by
  have product_eq : ∀ i j l, product1_5 i j l = integralMul coefficients₁ (quadrics 5) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_5 5 span1_5 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
