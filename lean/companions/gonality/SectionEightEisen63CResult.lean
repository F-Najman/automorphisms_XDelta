import SectionEightEisen63MixedTrace
import SectionEightEisen63MixedBoundary
import SectionEightEisen63CCoefficients
import SectionEightEisen63COperators

/-! # Exact Hecke trace and modularity at level 63 for mask 0x40840a0420502102 -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level63C
open IndependentWork.GenusEnumeration AlgebraicCurve ModularCurve

theorem norm_trace : normTrace63 (maskSub _ valid) = 33 :=
  mixed_trace63 valid sturm e w (rank valid) boundary (invariant valid)
    q expanded degrees degree_bound W A D (by decide : (206388 : ℤ) ≠ 0)
    pivots heckeChecked diamondChecked (by rw [traceChecked]; norm_num)

theorem strict_trace : Strict63 (maskSub _ valid) := by
  apply strict_of_bound63
  rw [norm_trace]
  norm_num

theorem trace_eq : fullTrace (maskSub _ valid) 2 (by decide) = 33 := by
  rw [trace_comparison]
  exact norm_trace

theorem trace_bound : (33 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) :=
  trace_eq.ge

theorem modular_analytic :
    ∀ u : Analytic.Aut (gammaDelta 63 (maskSub _ valid)), Analytic.IsModular u :=
  (apply63 valid mem_rows strict_trace).1

theorem modular_fourier :
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 63 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 63 (maskSub _ valid)), IsFourierModular 63 (maskSub _ valid) ι a :=
  (apply63 valid mem_rows strict_trace).2

#print axioms norm_trace
#print axioms strict_trace
#print axioms trace_eq
#print axioms trace_bound
#print axioms modular_analytic
#print axioms modular_fourier

end Paper60.OggPort.Scan.Eisen.Level63C
