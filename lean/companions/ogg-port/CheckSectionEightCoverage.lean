import CheckSectionEightOrdinary
import CheckTableOneGeometric
import Paper60.SectionEight.Central21
import Paper60.SectionEight.Central48Classification
import Paper60.SectionEight.DiamondClassification
import Paper60.Row30.Classification

/-! Section 8. Count entries with proved full orders separately in the
three lists of 37, 8 and 42 curves. Table 2 overlaps these families and
does not enter this count. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Paper60.SectionEight

open ModularCurve OggPort ClaudeWork.CorollaryX1 NormalizerLean
local notation "Qb" => AlgebraicClosure ℚ

/-- Level and full order for the eight curves in §8(b). -/
def section8b : Finset (ℕ × ℕ) :=
  {(13, 12), (16, 8), (18, 12), (20, 16), (21, 24), (22, 20), (24, 16), (30, 32)}

private theorem from_corollary {N m : ℕ} [NeZero N]
    (hN : N ∈ ({13, 16, 18, 20} : Finset ℕ))
    (hm : 2 ^ N.primeFactors.card * (N.totient / 2) = m) :
    Nat.card (X1Aut N) = m ∧ ∀ u : X1Aut N, Analytic.IsModular u :=
  let c := corollary_1_2_small N hN
  ⟨c.card_aut.trans hm, fun u => (c.modular_descends u).1⟩

theorem section8b_analytic {N m : ℕ} [NeZero N] (h : (N, m) ∈ section8b) :
    Nat.card (X1Aut N) = m ∧ ∀ u : X1Aut N, Analytic.IsModular u := by
  simp only [section8b, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact from_corollary (by decide) (by decide +kernel)
  · exact from_corollary (by decide) (by decide +kernel)
  · exact from_corollary (by decide) (by decide +kernel)
  · exact from_corollary (by decide) (by decide +kernel)
  · exact ⟨Central21.card_aut, Central21.all_modular⟩
  · exact Diamond22.classification_22
  · exact Central48.classification_24
  · exact Row30.x1_classification

theorem section8b_fourier (ι : Qb →ₐ[ℚ] ℂ) {N m : ℕ} [NeZero N] (h : (N, m) ∈ section8b) :
    let K := xHFunctionFieldBar N (pmOne N)
    Nat.card (K ≃ₐ[Qb] K) = m ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular N (pmOne N) ι a := by
  obtain ⟨hc, hm⟩ := section8b_analytic h
  have hp : 0 < m := (show ∀ x ∈ section8b, 0 < x.2 by decide +kernel) _ h
  refine ⟨(fourier_counts_of_positive N (pmOne N) ι hp hc).1, fun a => ?_⟩
  obtain ⟨u, hu⟩ := exists_analyticAutDescends N (pmOne N) ι a⁻¹
  exact ⟨u, hu, hm u⟩

/-- The three indexing sets for section8a_full_order, section8b_fourier and
TableOne.geometric_orders together account for 64 entries of the 87. -/
theorem section8_checked_count :
    X0Batch.fullIndices.card + section8b.card + OggPort.TableOne.provedRows.card = 64 := by
  rw [X0Batch.card_fullIndices, OggPort.TableOne.card_provedRows]
  decide +kernel

end Paper60.SectionEight

#print axioms Paper60.SectionEight.section8b_analytic
#print axioms Paper60.SectionEight.section8b_fourier
#print axioms Paper60.SectionEight.section8_checked_count
