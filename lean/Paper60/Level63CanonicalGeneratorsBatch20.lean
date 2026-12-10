import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_0 : ∀ i j, inSpan coefficients₂ 0 span2_0 i j := by
  have product_eq : ∀ i j l, product2_0 i j l = integralMul coefficients₂ (quadrics 0) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_0 0 span2_0 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_1 : ∀ i j, inSpan coefficients₂ 1 span2_1 i j := by
  have product_eq : ∀ i j l, product2_1 i j l = integralMul coefficients₂ (quadrics 1) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_1 1 span2_1 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_2 : ∀ i j, inSpan coefficients₂ 2 span2_2 i j := by
  have product_eq : ∀ i j l, product2_2 i j l = integralMul coefficients₂ (quadrics 2) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_2 2 span2_2 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
