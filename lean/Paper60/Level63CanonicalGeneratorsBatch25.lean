import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_15 : ∀ i j, inSpan coefficients₂ 15 span2_15 i j := by
  have product_eq : ∀ i j l, product2_15 i j l = integralMul coefficients₂ (quadrics 15) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_15 15 span2_15 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_16 : ∀ i j, inSpan coefficients₂ 16 span2_16 i j := by
  have product_eq : ∀ i j l, product2_16 i j l = integralMul coefficients₂ (quadrics 16) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_16 16 span2_16 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_17 : ∀ i j, inSpan coefficients₂ 17 span2_17 i j := by
  have product_eq : ∀ i j l, product2_17 i j l = integralMul coefficients₂ (quadrics 17) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_17 17 span2_17 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
