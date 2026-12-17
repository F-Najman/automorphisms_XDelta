import SectionEightEisen63Norm
import CheckScanCriterion
import CheckEightScan

/-! # Modularity for the two level-63 subgroups with trace at least 30

Apply the CM bound directly to the two entries of the level-63 enumeration.
This does not require the global list of remaining jobs or its cardinality.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration Kernel
open AlgebraicCurve ModularCurve

private def rows63 := passed true 63 [(3,2),(7,1)] 0 unchanged

private theorem checked63 :
    certified true 63 [(3,2),(7,1)] 0 rows63.length unchanged = true := by
  decide +kernel

/-- The good-prime trace branch of the modularity criterion at 2. -/
private theorem apply63 {m : ℕ} (hv : validB 63 m = true) (hm : (m,12) ∈ rows63)
    (ht : Strict63 (maskSub m hv)) :
    (∀ u : Analytic.Aut (gammaDelta 63 (maskSub m hv)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 63 (maskSub m hv) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 63 (maskSub m hv)), IsFourierModular 63 (maskSub m hv) ι a := by
  obtain ⟨_, hg, _, hc⟩ := passes_of_mem (N := 63) (by decide) (by decide)
    (sound_unchanged _) checked63 ⟨(m, 12), hm⟩
  have hn := neg_one_mem_maskSub hv
  exact ⟨modularityCriterion_analytic _ 2 (by decide) hn hg (.inl ⟨hc, ht.1⟩),
    fun ι => modularityCriterion _ 2 (by decide) ι hn (.inl ⟨hc, ht.1⟩)⟩

namespace Level63A

private theorem mem_rows : (0x4490014002800922, 12) ∈ rows63 := by decide +kernel

theorem lower (hv : validB 63 0x4490014002800922 = true) :
    (30 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  rw [trace_comparison]
  exact norm_trace

theorem trace_bound : (30 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) :=
  lower valid

theorem modular_analytic :
    ∀ u : Analytic.Aut (gammaDelta 63 (maskSub _ valid)), Analytic.IsModular u :=
  (apply63 valid mem_rows strict_trace).1

theorem modular_fourier :
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 63 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 63 (maskSub _ valid)), IsFourierModular 63 (maskSub _ valid) ι a :=
  (apply63 valid mem_rows strict_trace).2

#print axioms lower
#print axioms trace_bound
#print axioms modular_analytic
#print axioms modular_fourier

end Level63A

namespace Level63B

private theorem mem_rows : (0x6880800180010116, 12) ∈ rows63 := by decide +kernel

theorem lower (hv : validB 63 0x6880800180010116 = true) :
    (30 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  rw [trace_comparison]
  exact norm_trace

theorem trace_bound : (30 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) :=
  lower valid

theorem modular_analytic :
    ∀ u : Analytic.Aut (gammaDelta 63 (maskSub _ valid)), Analytic.IsModular u :=
  (apply63 valid mem_rows strict_trace).1

theorem modular_fourier :
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 63 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 63 (maskSub _ valid)), IsFourierModular 63 (maskSub _ valid) ι a :=
  (apply63 valid mem_rows strict_trace).2

#print axioms lower
#print axioms trace_bound
#print axioms modular_analytic
#print axioms modular_fourier

end Level63B

end Paper60.OggPort.Scan.Eisen
