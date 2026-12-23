import Paper60.FullScanWork.Full69Scan
import Paper60.FullScanWork.Genus69
import Paper60.FullScanWork.Uniform69

/-! The compact analytic curve `X₀(N)` has genus at least two for `N > 200`. -/

namespace Paper60.SectionSeven

open CongruenceSubgroup FullScanSpec FullScanWork

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem exactLevels_threshold_positive :
    Levels.exactLevels.all (fun N => decide (0 < threshold12 N)) = true := by
  decide +kernel

private theorem threshold_positive {N : ℕ} [NeZero N] (hN : 200 < N) : 0 < threshold12 N := by
  by_cases hex : N ∈ Levels.exactLevels
  · exact of_decide_eq_true (List.all_eq_true.mp exactLevels_threshold_positive N hex)
  by_cases hcan : N ∈ candidates
  · by_contra! h
    exact hex ((Full69Scan.result N hN).mp ⟨hcan, Or.inl h⟩)
  have hG : G N < 1 := lt_of_not_ge fun h => hcan ⟨by omega, h⟩
  have htypes : ∀ p ∈ N.primeFactors, localType p (N.factorization p) 0 := by
    intro p _
    unfold localType
    split <;> simp [CMScanSpec.twoTypes, CMScanSpec.oddTypes]
  have hscore : 0 ≤ paperScore N (fun _ => 0) := by
    classical
    unfold paperScore
    refine Finset.sum_nonneg fun D _ => mul_nonneg (by positivity) ?_
    refine Finset.prod_nonneg fun p _ => ?_
    exact_mod_cast (Uniform69.lwR_nonneg p (N.factorization p) D 0)
  exact lt_of_le_of_lt (by omega) (Uniform69.uniform (NeZero.ne N) hG (fun _ => 0) htypes)

/-- The compact analytic modular curve `X₀(N)` has genus at least two above level 200. -/
theorem two_le_genus_gamma0_of_gt_200 (N : ℕ) [NeZero N] (hN : 200 < N) :
    2 ≤ Analytic.genus (Gamma0 N) := by
  have h := Genus69.twelve_genus N
  have ht := threshold_positive hN
  omega

end Paper60.SectionSeven
