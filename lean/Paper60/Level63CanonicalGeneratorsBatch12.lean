import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked1_6 : ∀ i j, inSpan coefficients₁ 6 span1_6 i j := by
  have product_eq : ∀ i j l, product1_6 i j l = integralMul coefficients₁ (quadrics 6) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_6 6 span1_6 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_7 : ∀ i j, inSpan coefficients₁ 7 span1_7 i j := by
  have product_eq : ∀ i j l, product1_7 i j l = integralMul coefficients₁ (quadrics 7) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_7 7 span1_7 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked1_8 : ∀ i j, inSpan coefficients₁ 8 span1_8 i j := by
  have product_eq : ∀ i j l, product1_8 i j l = integralMul coefficients₁ (quadrics 8) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₁ product1_8 8 span1_8 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
