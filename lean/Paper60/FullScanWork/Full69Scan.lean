import Paper60.FullScanWork.Prefix69
import Paper60.FullScanWork.Remaining69

/-! # Proposition 6.9, complete scan above 200

Checked (kernel, axioms `propext`, `Classical.choice`, `Quot.sound`):
* `Prefix69.result` : every level `201 ≤ n ≤ 500`;
* `upper_levels`   : the 30 published levels above 500 are candidates and flagged;
* `reduction`      : `Goal.Full69Scan` follows from
  `Remaining` : no candidate `n > 500` outside `exactLevels` is flagged;
* `remaining`      : `Remaining`, from `Remaining69.all_good` (the sharded kernel scan of all
  2,370,285 real candidates, see `Remaining69.lean`);
* `result : Goal.Full69Scan`. -/

namespace Paper60.FullScanWork.Full69Scan

open Paper60.FullScanSpec Paper60.FullScanWork.Verdict69 Paper60.FullScanWork.ClassTab69

def upperLevels : List ℕ := Levels.exactLevels.filter (fun n => 500 < n)

set_option maxRecDepth 100000 in
theorem upper_ok : upperLevels.all (fun n => verdict n Data69.classSmall) = true := by
  decide +kernel

theorem upper_levels : ∀ n ∈ Levels.exactLevels, 500 < n → n ∈ candidates ∧ flagged n := by
  intro n hn h500
  have hv : verdict n Data69.classSmall = true :=
    List.all_eq_true.mp upper_ok n (List.mem_filter.mpr ⟨hn, by simpa using h500⟩)
  exact (verdict_sound (by omega) Prefix69.tab_ok hv).mpr hn

/-- The remaining (large) part of the scan. -/
def Remaining : Prop := ∀ n ∈ candidates, 500 < n → n ∉ Levels.exactLevels → ¬ flagged n

theorem reduction (H : Remaining) : Goal.Full69Scan := by
  intro n h200
  by_cases h500 : n ≤ 500
  · exact Prefix69.result n h200 h500
  · push Not at h500
    by_cases hmem : n ∈ Levels.exactLevels
    · exact ⟨fun _ => hmem, fun _ => upper_levels n hmem h500⟩
    · exact ⟨fun hc => absurd hc.2 (H n hc.1 h500 hmem), fun h => absurd h hmem⟩

/-- The large part of the scan, certified by `Remaining69`. -/
theorem remaining : Remaining := Remaining69.all_good

theorem result : Paper60.FullScanSpec.Goal.Full69Scan := reduction remaining

/-- Conversely `Remaining` is implied by the goal: the reduction loses nothing. -/
theorem remaining_of_goal (H : Goal.Full69Scan) : Remaining := by
  intro n hc h500 hmem hf
  exact hmem ((H n (by omega)).mp ⟨hc, hf⟩)

end Paper60.FullScanWork.Full69Scan
