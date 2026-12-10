import Paper60.Level63CanonicalGeneratorsBatch10
import Paper60.Level63CanonicalGeneratorsBatch11
import Paper60.Level63CanonicalGeneratorsBatch12
import Paper60.Level63CanonicalGeneratorsBatch13
import Paper60.Level63CanonicalGeneratorsBatch14
import Paper60.Level63CanonicalGeneratorsBatch15
import Paper60.Level63CanonicalGeneratorsBatch16
import Paper60.Level63CanonicalGeneratorsBatch20
import Paper60.Level63CanonicalGeneratorsBatch21
import Paper60.Level63CanonicalGeneratorsBatch22
import Paper60.Level63CanonicalGeneratorsBatch23
import Paper60.Level63CanonicalGeneratorsBatch24
import Paper60.Level63CanonicalGeneratorsBatch25
import Paper60.Level63CanonicalGeneratorsBatch26

/-! Both characteristic-zero generators preserve the span of the 21 released quadrics,
hence preserve their common zero locus. -/

namespace Paper60.Level63.CanonicalGenerators

open scoped BigOperators Matrix

def spanCoefficients1 : Fin 21 → Fin 21 → Fin 8 → ℤ :=
  ![span1_0, span1_1, span1_2, span1_3, span1_4, span1_5, span1_6, span1_7, span1_8, span1_9, span1_10, span1_11, span1_12, span1_13, span1_14, span1_15, span1_16, span1_17, span1_18, span1_19, span1_20]

theorem spanCoefficients1_checked (q : Fin 21) (i j : Fin 9) :
    inSpan coefficients₁ q (spanCoefficients1 q) i j := by
  fin_cases q
  · exact span_checked1_0 i j
  · exact span_checked1_1 i j
  · exact span_checked1_2 i j
  · exact span_checked1_3 i j
  · exact span_checked1_4 i j
  · exact span_checked1_5 i j
  · exact span_checked1_6 i j
  · exact span_checked1_7 i j
  · exact span_checked1_8 i j
  · exact span_checked1_9 i j
  · exact span_checked1_10 i j
  · exact span_checked1_11 i j
  · exact span_checked1_12 i j
  · exact span_checked1_13 i j
  · exact span_checked1_14 i j
  · exact span_checked1_15 i j
  · exact span_checked1_16 i j
  · exact span_checked1_17 i j
  · exact span_checked1_18 i j
  · exact span_checked1_19 i j
  · exact span_checked1_20 i j

theorem gen₁_transport (z : ℂ) (hz : rootEquation z) (q : Fin 21) :
    (denominator : ℂ) • (gen₁ z * quadric q * (gen₁ z)ᵀ) =
      ∑ k, eval z (spanCoefficients1 q k) • quadric k :=
  transport_eq z hz coefficients₁ q (spanCoefficients1 q) (spanCoefficients1_checked q)

theorem gen₁_preserves_onCone (z : ℂ) (hz : rootEquation z) (x : Fin 9 → ℂ)
    (hx : onCone x) : onCone (x ᵥ* gen₁ z) :=
  fun q => quadric_preserved z hz coefficients₁ q (spanCoefficients1 q)
    (spanCoefficients1_checked q) x hx

def spanCoefficients2 : Fin 21 → Fin 21 → Fin 8 → ℤ :=
  ![span2_0, span2_1, span2_2, span2_3, span2_4, span2_5, span2_6, span2_7, span2_8, span2_9, span2_10, span2_11, span2_12, span2_13, span2_14, span2_15, span2_16, span2_17, span2_18, span2_19, span2_20]

theorem spanCoefficients2_checked (q : Fin 21) (i j : Fin 9) :
    inSpan coefficients₂ q (spanCoefficients2 q) i j := by
  fin_cases q
  · exact span_checked2_0 i j
  · exact span_checked2_1 i j
  · exact span_checked2_2 i j
  · exact span_checked2_3 i j
  · exact span_checked2_4 i j
  · exact span_checked2_5 i j
  · exact span_checked2_6 i j
  · exact span_checked2_7 i j
  · exact span_checked2_8 i j
  · exact span_checked2_9 i j
  · exact span_checked2_10 i j
  · exact span_checked2_11 i j
  · exact span_checked2_12 i j
  · exact span_checked2_13 i j
  · exact span_checked2_14 i j
  · exact span_checked2_15 i j
  · exact span_checked2_16 i j
  · exact span_checked2_17 i j
  · exact span_checked2_18 i j
  · exact span_checked2_19 i j
  · exact span_checked2_20 i j

theorem gen₂_transport (z : ℂ) (hz : rootEquation z) (q : Fin 21) :
    (denominator : ℂ) • (gen₂ z * quadric q * (gen₂ z)ᵀ) =
      ∑ k, eval z (spanCoefficients2 q k) • quadric k :=
  transport_eq z hz coefficients₂ q (spanCoefficients2 q) (spanCoefficients2_checked q)

theorem gen₂_preserves_onCone (z : ℂ) (hz : rootEquation z) (x : Fin 9 → ℂ)
    (hx : onCone x) : onCone (x ᵥ* gen₂ z) :=
  fun q => quadric_preserved z hz coefficients₂ q (spanCoefficients2 q)
    (spanCoefficients2_checked q) x hx

end Paper60.Level63.CanonicalGenerators
