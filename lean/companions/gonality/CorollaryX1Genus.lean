import SectionSevenReduction
import Paper60.ClaudeWork.CorollaryX1Small

/-! # The exact level range of Corollary 1.2

In the finite scan the signed subgroup has just two elements. We can
therefore use a single mask at each level, including the gaps 14 and 15.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open IndependentWork.GenusEnumeration NormalizerLean ClaudeWork.CorollaryX1

private def signs (n : ℕ) := 2 + 2 ^ (n - 1)

private theorem signs_check :
    ((List.range' 13 188).all fun n =>
      validB n (signs n) && (sizeB n (signs n) == 2) &&
      (genusTwoB n (signs n) 2 == decide (n = 13 ∨ 16 ≤ n))) = true := by
  decide +kernel

theorem genus_x1_iff (N : ℕ) [NeZero N] :
    2 ≤ Analytic.genus (gammaDelta N (pmOne N)) ↔ N = 13 ∨ 16 ≤ N := by
  by_cases h : N ≤ 12
  · have := IndependentWork.SmallGenus.result N h (pmOne N)
    omega
  by_cases ht : 200 < N
  · exact iff_of_true (Scan.genus_ge_two _ (Subgroup.mem_zpowers _) ht) (by omega)
  have hc := List.all_eq_true.mp signs_check N (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hv, hs⟩, hg⟩ := hc
  have he : pmOne N = maskSub _ hv := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (neg_one_mem_maskSub hv)) ?_
    rw [card_maskSub, hs, card_pmOne (by omega)]
  rw [he, two_le_genus_maskSub_iff, hs, hg, decide_eq_true_eq]

/-- Corollary 1.2 for the full range in the manuscript. -/
theorem corollary12_analytic (classification : AnalyticClassification) (N : ℕ) [NeZero N]
    (hn : N = 13 ∨ 16 ≤ N) : X1AutomorphismConclusion N :=
  corollary_1_2_full classification N (by omega) (by omega) ((genus_x1_iff N).mpr hn)

#print axioms genus_x1_iff
#print axioms corollary12_analytic
end Paper60.OggPort
