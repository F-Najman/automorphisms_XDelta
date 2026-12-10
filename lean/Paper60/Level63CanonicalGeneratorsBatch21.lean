import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_3 : ∀ i j, inSpan coefficients₂ 3 span2_3 i j := by
  have product_eq : ∀ i j l, product2_3 i j l = integralMul coefficients₂ (quadrics 3) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_3 3 span2_3 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_4 : ∀ i j, inSpan coefficients₂ 4 span2_4 i j := by
  have product_eq : ∀ i j l, product2_4 i j l = integralMul coefficients₂ (quadrics 4) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_4 4 span2_4 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_5 : ∀ i j, inSpan coefficients₂ 5 span2_5 i j := by
  have product_eq : ∀ i j l, product2_5 i j l = integralMul coefficients₂ (quadrics 5) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_5 5 span2_5 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
