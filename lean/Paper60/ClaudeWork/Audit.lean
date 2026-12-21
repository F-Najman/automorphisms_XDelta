import Paper60.ClaudeWork.DescentModular
import Paper60.ClaudeWork.CorollaryX1Levels
import Paper60.ClaudeWork.DescentCorollaries
import Paper60.ClaudeWork.Corollary105

/-! Axiom audit of the results in `Paper60/ClaudeWork/` (branch `claude/paper60-corollaries`).
Run with `lake env lean Paper60/ClaudeWork/Audit.lean`; every line should report only
`propext`, `Classical.choice` and `Quot.sound`. -/

open Paper60.ClaudeWork

-- Lemma 8.2 (last step) and Remark 9.2: modularity is preserved along X_Δ(N) → X_Δ'(N).
#print axioms DescentModular.isModular_iff_of_descends
#print axioms DescentModular.lemma_8_2_conclusion
-- §10 and Corollary 1.2: modular automorphisms of X₁(N), and all automorphisms given Theorem 1.1.
#print axioms CorollaryX1.card_modularAut_X1
#print axioms CorollaryX1.corollary_1_2
#print axioms CorollaryX1.corollary_1_2_at_13'
#print axioms CorollaryX1.corollary_1_2_at_16'
#print axioms CorollaryX1.corollary_1_2_at_18'
-- Corollary 1.3.
#print axioms CorollaryX1.corollary_1_3
-- Corollary 1.2, second sentence: automorphisms of X₁(N) descend to X₀(N).
#print axioms DescentCorollaries.normalizerAut_descends
#print axioms DescentCorollaries.projective_normalizer_pmOne_le_top
#print axioms DescentCorollaries.corollary_1_2_descends
#print axioms DescentCorollaries.corollary_1_2_descends_at_13
#print axioms DescentCorollaries.corollary_1_2_descends_at_16
#print axioms DescentCorollaries.corollary_1_2_descends_at_18
-- Remark 9.2.
#print axioms DescentCorollaries.remark_9_2
#print axioms DescentCorollaries.remark_9_2_at_63
#print axioms DescentCorollaries.remark_9_2_at_108
-- Corollary 10.4 (`cor:order`): descent to X₀(N) when h_Δ = h(N), the modular count i_Δ·s_Δ, and #Aut given Theorem 1.1.
#print axioms Corollary105.projective_normalizer_le_top_iff
#print axioms Corollary105.modular_descends_of_hDelta
#print axioms Corollary105.modular_descends_iff
#print axioms Corollary105.card_modularAut_of_hDelta
#print axioms Corollary105.card_modularAut_of_hDelta_of_not_dvd
#print axioms Corollary105.corollary_10_5
#print axioms Corollary105.corollary_10_5_of_not_dvd
