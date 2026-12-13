import Paper60.SectionSeven.ResidualSource11T2
import Paper60.SectionSeven.ResidualSource23T3
import Paper60.SectionSeven.ResidualSource23T5
import Paper60.SectionSeven.ResidualSource33T7
import Paper60.SectionSeven.ResidualSource35T2
import Paper60.SectionSeven.ResidualSource68T3
import Paper60.SectionSeven.ResidualSource75T2
import Paper60.SectionSeven.ResidualSource104T3
import Paper60.SectionSeven.ResidualSource110T3
import Paper60.SectionSeven.ResidualSource78T5
import Paper60.SectionSeven.ResidualSource78T7
import Paper60.SectionSeven.ResidualSource128T3
import Paper60.SectionSeven.ResidualSource266T5
import Paper60.SectionSeven.ResidualSource96T7
import Paper60.SectionSeven.ResidualSource47T2
import Paper60.SectionSeven.ResidualSource47T5
import Paper60.SectionSeven.ResidualSource59T2
import Paper60.SectionSeven.ResidualSource59T3
import Paper60.SectionSeven.ResidualSource59T5
import Paper60.SectionSeven.ResidualSource71T2
import Paper60.SectionSeven.ResidualSource71T3
import Paper60.SectionSeven.ResidualSource71T5
import Paper60.SectionSeven.ResidualSource83T2
import Paper60.SectionSeven.ResidualSource107T3
import Paper60.SectionSeven.ResidualSource131T3
import Paper60.SectionSeven.ResidualSource227T2
import Paper60.SectionSeven.ResidualSource239T2
import Paper60.SectionSeven.ResidualSource251T2
import Paper60.SectionSeven.ResidualSource212T3
import Paper60.SectionSeven.ResidualSource116T3
import Paper60.SectionSeven.ResidualSource123T5
import Paper60.SectionSeven.ResidualSource62T3
import Paper60.SectionSeven.ResidualSource87T2
import Paper60.SectionSeven.ResidualSource158T3
import Paper60.SectionSeven.ResidualSource87T5
import Paper60.SectionSeven.ResidualSource62T5

/-! Explicit strict trace certificates at levels on the residual Section 7 list. -/

namespace Paper60.SectionSeven

/-- Residual levels verified using the eta quotient Hecke matrices. -/
def residualTraceLevels : List ℕ := [208, 212, 213, 214, 220, 225, 227, 230, 232, 234, 235, 236, 239, 245, 246, 248, 249, 251, 253, 256, 261, 262, 264, 266, 272, 275, 276, 282, 284, 288, 295, 299, 312, 316, 330, 348, 354, 372, 390, 396, 414, 426]

set_option maxHeartbeats 0 in
theorem residualTraceLevels_spec :
    residualTraceLevels.Nodup ∧ residualTraceLevels.length = 42 ∧
      residualTraceLevels ⊆ residualX0 := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (residualTraceLevels.all fun n ↦ decide (n ∈ residualX0)) = true := by
    decide +kernel
  exact fun n hn ↦ of_decide_eq_true (List.all_eq_true.mp h n hn)

/-- Each certified residual level has a good prime satisfying the strict
diamond-corrected trace bound on every intermediate modular curve. -/
theorem residualTrace {N : ℕ} (h : N ∈ residualTraceLevels) : HasStrictTrace N := by
  simp only [residualTraceLevels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Residual.Source104T3.strictTrace208
  · exact Residual.Source212T3.strictTrace212
  · exact Residual.Source71T2.strictTrace213
  · exact Residual.Source107T3.strictTrace214
  · exact Residual.Source110T3.strictTrace220
  · exact Residual.Source75T2.strictTrace225
  · exact Residual.Source227T2.strictTrace227
  · exact Residual.Source23T3.strictTrace230
  · exact Residual.Source116T3.strictTrace232
  · exact Residual.Source78T5.strictTrace234
  · exact Residual.Source47T2.strictTrace235
  · exact Residual.Source59T3.strictTrace236
  · exact Residual.Source239T2.strictTrace239
  · exact Residual.Source35T2.strictTrace245
  · exact Residual.Source123T5.strictTrace246
  · exact Residual.Source62T3.strictTrace248
  · exact Residual.Source83T2.strictTrace249
  · exact Residual.Source251T2.strictTrace251
  · exact Residual.Source23T3.strictTrace253
  · exact Residual.Source128T3.strictTrace256
  · exact Residual.Source87T2.strictTrace261
  · exact Residual.Source131T3.strictTrace262
  · exact Residual.Source33T7.strictTrace264
  · exact Residual.Source266T5.strictTrace266
  · exact Residual.Source68T3.strictTrace272
  · exact Residual.Source11T2.strictTrace275
  · exact Residual.Source23T5.strictTrace276
  · exact Residual.Source47T5.strictTrace282
  · exact Residual.Source71T3.strictTrace284
  · exact Residual.Source96T7.strictTrace288
  · exact Residual.Source59T2.strictTrace295
  · exact Residual.Source23T3.strictTrace299
  · exact Residual.Source78T5.strictTrace312
  · exact Residual.Source158T3.strictTrace316
  · exact Residual.Source33T7.strictTrace330
  · exact Residual.Source87T5.strictTrace348
  · exact Residual.Source59T5.strictTrace354
  · exact Residual.Source62T5.strictTrace372
  · exact Residual.Source78T7.strictTrace390
  · exact Residual.Source33T7.strictTrace396
  · exact Residual.Source23T5.strictTrace414
  · exact Residual.Source71T5.strictTrace426

#print axioms residualTraceLevels_spec
#print axioms residualTrace

end Paper60.SectionSeven
