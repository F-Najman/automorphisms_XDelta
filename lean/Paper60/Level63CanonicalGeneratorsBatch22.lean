import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_6 : ∀ i j, inSpan coefficients₂ 6 span2_6 i j := by
  have product_eq : ∀ i j l, product2_6 i j l = integralMul coefficients₂ (quadrics 6) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_6 6 span2_6 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_7 : ∀ i j, inSpan coefficients₂ 7 span2_7 i j := by
  have product_eq : ∀ i j l, product2_7 i j l = integralMul coefficients₂ (quadrics 7) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_7 7 span2_7 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_8 : ∀ i j, inSpan coefficients₂ 8 span2_8 i j := by
  have product_eq : ∀ i j l, product2_8 i j l = integralMul coefficients₂ (quadrics 8) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_8 8 span2_8 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
