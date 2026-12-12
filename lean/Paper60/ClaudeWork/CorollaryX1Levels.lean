import Paper60.ClaudeWork.CorollaryX1
import Paper60.X13ModelWork.Classification
import Paper60.OpenAILevel16Work.Classification
import Paper60.X18ModelWork.Classification

/-!
# Corollary 1.2 unconditionally at levels 13, 16 and 18

At these levels the compact analytic classification of Theorem 1.1 is proved
(`result_for_level`), so Corollary 1.2 holds without hypotheses: every automorphism of
`X₁(N)` is modular, and the order `2^ω(N) φ(N)/2` of the modular group (Kim–Koo, Lang)
gives `12`, `8`, `12`.
-/

namespace Paper60.ClaudeWork.CorollaryX1

open Paper60 Paper60.Analytic

/-- Corollary 1.2 at level 13: all automorphisms of `X₁(13)` are modular, and there are 12. -/
theorem corollary_1_2_at_13' :
    (∀ u : Analytic.Aut (gammaDelta 13 (NormalizerLean.pmOne 13)), Analytic.IsModular u) ∧
      Nat.card (Analytic.Aut (gammaDelta 13 (NormalizerLean.pmOne 13))) = 12 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 13 (NormalizerLean.pmOne 13)) :=
    X13ModelWork.Classification.genus_pm13.ge
  have h := corollary_1_2_of_level 13 (by norm_num) (by norm_num)
    (X13ModelWork.Classification.result_for_level _ (Subgroup.mem_zpowers _) hg)
  refine ⟨h.1, h.2.trans ?_⟩
  decide +kernel

/-- Corollary 1.2 at level 16: all automorphisms of `X₁(16)` are modular, and there are 8. -/
theorem corollary_1_2_at_16' :
    (∀ u : Analytic.Aut (gammaDelta 16 (NormalizerLean.pmOne 16)), Analytic.IsModular u) ∧
      Nat.card (Analytic.Aut (gammaDelta 16 (NormalizerLean.pmOne 16))) = 8 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 16 (NormalizerLean.pmOne 16)) :=
    OpenAILevel16Work.Classification.genus_pmOne.ge
  have h := corollary_1_2_of_level 16 (by norm_num) (by norm_num)
    (OpenAILevel16Work.Classification.result_for_level _ (Subgroup.mem_zpowers _) hg)
  refine ⟨h.1, h.2.trans ?_⟩
  decide +kernel

/-- Corollary 1.2 at level 18: all automorphisms of `X₁(18)` are modular, and there are 12. -/
theorem corollary_1_2_at_18' :
    (∀ u : Analytic.Aut (gammaDelta 18 (NormalizerLean.pmOne 18)), Analytic.IsModular u) ∧
      Nat.card (Analytic.Aut (gammaDelta 18 (NormalizerLean.pmOne 18))) = 12 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 18 (NormalizerLean.pmOne 18)) :=
    X18ModelWork.ModularCount.genus_pm18.ge
  have h := corollary_1_2_of_level 18 (by norm_num) (by norm_num)
    (X18ModelWork.Classification.result_for_level _ (Subgroup.mem_zpowers _) hg)
  refine ⟨h.1, h.2.trans ?_⟩
  decide +kernel

theorem corollary_1_2_at_13 :
    Nat.card (Analytic.Aut (gammaDelta 13 (NormalizerLean.pmOne 13))) = 12 :=
  corollary_1_2_at_13'.2

theorem corollary_1_2_at_16 :
    Nat.card (Analytic.Aut (gammaDelta 16 (NormalizerLean.pmOne 16))) = 8 :=
  corollary_1_2_at_16'.2

theorem corollary_1_2_at_18 :
    Nat.card (Analytic.Aut (gammaDelta 18 (NormalizerLean.pmOne 18))) = 12 :=
  corollary_1_2_at_18'.2

end Paper60.ClaudeWork.CorollaryX1
