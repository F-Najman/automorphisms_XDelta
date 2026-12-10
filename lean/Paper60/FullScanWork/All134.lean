import Paper60.FullScanTargets
import Paper60.FullScanWork.Small69
import Paper60.FullScanWork.Full69Scan

/-! # All 134 flagged candidates

`result : Goal.All134` (from `Full69Scan.remaining`, the kernel scan of all real candidates).

Checked here (kernel, axioms `propext`, `Classical.choice`, `Quot.sound`):
* `Small69.le200_iff` : for every `n ≤ 200`, `n ∈ candidates ∧ flagged n ↔ n ∈ smallFails`
  (76 levels; members by crude real membership and an explicit even selection, the other
  levels by exhaustive refutation of all even selections);
* `known_flagged` : all 134 levels of `smallFails ++ exactLevels` are flagged candidates;
* `of_full69` : `Goal.Full69Scan → Goal.All134` with `F = (smallFails ++ exactLevels).toFinset`;
* `of_remaining` : `Full69Scan.Remaining → Goal.All134`;
* `remaining_of_all134` : conversely `Goal.All134 → Full69Scan.Remaining`, so the
  reduction is lossless: `Goal.All134 ↔ Remaining` (`iff_remaining`).

`Full69Scan.Remaining` is proved in `Remaining69.lean` (see `STATUS69.md`). -/

namespace Paper60.FullScanWork.All134

open Paper60.FullScanSpec Paper60.FullScanWork.Small69

/-- The 134 flagged candidates. -/
def allFails : List ℕ := smallFails ++ Levels.exactLevels

theorem allFails_nodup : allFails.Nodup := by decide +kernel

theorem allFails_card : allFails.toFinset.card = 134 := by
  rw [List.toFinset_card_of_nodup allFails_nodup]; rfl

theorem exact_gt : ∀ n ∈ Levels.exactLevels, 200 < n := by decide +kernel

theorem exact_flagged (n : ℕ) (hn : n ∈ Levels.exactLevels) : n ∈ candidates ∧ flagged n := by
  have h200 := exact_gt n hn
  by_cases h500 : n ≤ 500
  · exact (Prefix69.result n h200 h500).mpr hn
  · exact Full69Scan.upper_levels n hn (by omega)

theorem known_flagged (n : ℕ) (hn : n ∈ allFails) : n ∈ candidates ∧ flagged n := by
  rcases List.mem_append.mp hn with h | h
  · exact (le200_iff n (mem_smallFails_le h).2).mpr h
  · exact exact_flagged n h

theorem of_full69 (H : Goal.Full69Scan) : Goal.All134 := by
  refine ⟨allFails.toFinset, fun n => ?_, allFails_card⟩
  rw [List.mem_toFinset]
  refine ⟨known_flagged n, fun hc => ?_⟩
  by_cases h200 : n ≤ 200
  · exact List.mem_append_left _ ((le200_iff n h200).mp hc)
  · exact List.mem_append_right _ ((H n (by omega)).mp hc)

theorem of_remaining (H : Full69Scan.Remaining) : Goal.All134 :=
  of_full69 (Full69Scan.reduction H)

theorem remaining_of_all134 (H : Goal.All134) : Full69Scan.Remaining := by
  obtain ⟨F, hF, hcard⟩ := H
  have hsub : allFails.toFinset ⊆ F := fun n hn =>
    (hF n).mpr (known_flagged n (List.mem_toFinset.mp hn))
  have heq : allFails.toFinset = F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, allFails_card])
  intro n hc h500 hmem hf
  have hn : n ∈ allFails := List.mem_toFinset.mp (heq ▸ (hF n).mpr ⟨hc, hf⟩)
  rcases List.mem_append.mp hn with h | h
  · have := (mem_smallFails_le h).2; omega
  · exact hmem h

theorem iff_remaining : Goal.All134 ↔ Full69Scan.Remaining :=
  ⟨remaining_of_all134, of_remaining⟩

/-- The 134 flagged candidates: `F = (smallFails ++ exactLevels).toFinset`. -/
theorem result : Paper60.FullScanSpec.Goal.All134 := of_remaining Full69Scan.remaining

end Paper60.FullScanWork.All134
