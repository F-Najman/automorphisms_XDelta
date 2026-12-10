import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_9 : ∀ i j, inSpan coefficients₂ 9 span2_9 i j := by
  have product_eq : ∀ i j l, product2_9 i j l = integralMul coefficients₂ (quadrics 9) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_9 9 span2_9 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_10 : ∀ i j, inSpan coefficients₂ 10 span2_10 i j := by
  have product_eq : ∀ i j l, product2_10 i j l = integralMul coefficients₂ (quadrics 10) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_10 10 span2_10 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_11 : ∀ i j, inSpan coefficients₂ 11 span2_11 i j := by
  have product_eq : ∀ i j l, product2_11 i j l = integralMul coefficients₂ (quadrics 11) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_11 11 span2_11 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
