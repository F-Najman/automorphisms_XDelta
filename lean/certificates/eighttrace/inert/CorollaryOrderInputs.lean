import CorollariesAfterTraces
import Check120
import Check69
import Check84
import CheckTable1Row19
import Grid96Orders
import Paper60.OpusBases.X34.Classification
import Paper60.OpusBases.X43.Classification
import Paper60.OpusBases.X57.Classification
import Paper60.OpusBases.X60.Classification
import Paper60.OpusBases.X61.Classification
import Paper60.OpusBases.X80.Classification
import Paper60.OpusBases.X98.Classification
import Paper60.OpusBases.X100.Classification
import Paper60.OpusBases.W29.Full
import Paper60.OpusBases.W31.Full
import Paper60.OpusBases.T1R3.Classification
import Paper60.OpusBases.T1R4.Classification
import Paper60.OpusBases.T1R5.Classification
import Paper60.OpusBases.T1R9.Classification
import Paper60.OpusBases.T1R12.Classification
import Paper60.OpusBases.T1R27.Classification
import Batteries.Tactic.OpenPrivate

/-! # Order inputs for the corollaries

This file is the only dependency on the provisional order registration.
For every unregistered entry, check either that the subgroup is full or
that its generators and index identify a specific Table 1 subgroup.
Once the shared order list is empty, the proof of the classification
reduces to applying `analyticTheorem11_of_empty_orders`.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open IndependentWork.GenusEnumeration NormalizerLean
open private table_match from SectionEightOrders

private def extraLevels : List ℕ := [29, 31, 34, 43, 57, 60, 61, 80, 84, 96, 98, 100]
private def extraRows : List (Fin 42) := [3, 4, 5, 9, 12, 19, 27, 29, 32, 37, 38]

private theorem inputs_cover :
    (remainingOrders.all fun x =>
      decide (x.1 ∈ extraLevels ∧ x.2.2 = x.1.totient) ||
        extraRows.any (matchesTable x)) = true := by
  decide +kernel

private theorem top_modular {n : ℕ} [NeZero n] (hn : n ∈ extraLevels) :
    ∀ a : Analytic.Aut (gammaDelta n ⊤), Analytic.IsModular a := by
  simp only [extraLevels, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpusBases.W29.X0_29_full_aut.2.2
  · exact OpusBases.W31.X0_31_full_aut.2.2
  · exact OpusBases.X34.full34.2.2
  · exact OpusBases.X43.full43.2.2
  · exact OpusBases.X57.full57.2.2
  · exact OpusBases.X60.full60.2.2
  · exact OpusBases.X61.full61.2.2
  · exact OpusBases.X80.full80.2.2
  · exact X84.full84.2.2
  · exact X0Aut.X0_96_full_aut.2.2
  · exact OpusBases.X98.full98.2.2
  · exact OpusBases.X100.full100.2.2

private theorem row_modular {i : Fin 42} (hi : i ∈ extraRows) :
    let r := Table1.entries i
    ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  simp only [extraRows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpusBases.T1R3.table1_row3_full_aut.2
  · exact OpusBases.T1R4.table1_row4_full_aut.2
  · exact OpusBases.T1R5.table1_row5_full_aut.2
  · exact OpusBases.T1R9.table1_row9_full_aut.2
  · exact OpusBases.T1R12.table1_row12_full_aut.2
  · exact OpusFour.table1_row19_full_aut.2.2
  · exact OpusBases.T1R27.table1_row27_full_aut.2
  · exact (table1_row29_genus_full_aut_of_base OpusBases.X60.full60.2.2).2.2
  · exact OpusFour.table1_row32_full_aut.2.2
  · exact table1_row37_genus_full_aut.2.2
  · exact table1_row38_genus_full_aut.2.2

theorem corollary_orders (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) : ExclusionOn remainingOrders ι := by
  intro n m s _ hm hv
  obtain ⟨_,_,_,_,hc,hg,_⟩ :=
    eligible_remaining (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  apply (fourier_all_modular_iff n _ ι hg).mpr
  have hw := List.all_eq_true.mp inputs_cover _ hm
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hw
  rcases hw with ⟨hn,hs⟩ | ⟨i,hi,he⟩
  · have ht : maskSub m hv = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hc.trans (hs.trans (card_units n).symm))
    rw [ht]
    exact top_modular hn
  · have hn : n = (Table1.entries i).level := by
      simp only [matchesTable, Bool.and_eq_true, beq_iff_eq] at he
      exact he.1.1.1.1
    subst n
    rw [← table_match hv hc he]
    exact row_modular hi

end Paper60.OggPort.Scan

namespace Paper60.OggPort.Corollaries

theorem classification : AnalyticTheorem11 :=
  (theorem11_iff_orders_after_traces IsAlgClosed.lift).mpr (Scan.corollary_orders _)

theorem arithmetic (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    FourierClassification ι ∧ FourierCounts ι 63 delta63 9 96 48 48 :=
  (fourierTheorem11_iff ι).mpr classification

#print axioms Paper60.OggPort.Scan.corollary_orders
#print axioms classification
#print axioms arithmetic
end Paper60.OggPort.Corollaries
