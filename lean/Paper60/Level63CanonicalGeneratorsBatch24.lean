import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_12 : ∀ i j, inSpan coefficients₂ 12 span2_12 i j := by
  have product_eq : ∀ i j l, product2_12 i j l = integralMul coefficients₂ (quadrics 12) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_12 12 span2_12 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_13 : ∀ i j, inSpan coefficients₂ 13 span2_13 i j := by
  have product_eq : ∀ i j l, product2_13 i j l = integralMul coefficients₂ (quadrics 13) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_13 13 span2_13 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_14 : ∀ i j, inSpan coefficients₂ 14 span2_14 i j := by
  have product_eq : ∀ i j l, product2_14 i j l = integralMul coefficients₂ (quadrics 14) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_14 14 span2_14 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
