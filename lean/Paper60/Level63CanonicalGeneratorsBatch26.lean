import Paper60.Level63CanonicalGeneratorsCheck

namespace Paper60.Level63.CanonicalGenerators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem span_checked2_18 : ∀ i j, inSpan coefficients₂ 18 span2_18 i j := by
  have product_eq : ∀ i j l, product2_18 i j l = integralMul coefficients₂ (quadrics 18) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_18 18 span2_18 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_19 : ∀ i j, inSpan coefficients₂ 19 span2_19 i j := by
  have product_eq : ∀ i j l, product2_19 i j l = integralMul coefficients₂ (quadrics 19) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_19 19 span2_19 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

theorem span_checked2_20 : ∀ i j, inSpan coefficients₂ 20 span2_20 i j := by
  have product_eq : ∀ i j l, product2_20 i j l = integralMul coefficients₂ (quadrics 20) i j l := by
    decide +kernel
  have span_eq : ∀ i j, inSpanProduct coefficients₂ product2_20 20 span2_20 i j := by
    decide +kernel
  exact fun i j => inSpan_of_product _ _ _ _ i j product_eq (span_eq i j)

end Paper60.Level63.CanonicalGenerators
