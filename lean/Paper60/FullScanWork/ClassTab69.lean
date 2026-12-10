import Paper60.FullScanWork.Class69

/-! # Verified class-number tables

A table entry `(D, s, h)` is checked by `tabOK` (`3 ≤ D ≤ 10^7`, `D < 3(s+1)²`,
`#abSet D s = h`), whence `classBound D = h` (`hcl_eq`). -/

namespace Paper60.FullScanWork.ClassTab69

open Paper60.CMScanSpec Paper60.FullScanWork.Class69

def entOK (q : ℕ × ℕ × ℕ) : Bool :=
  decide (3 ≤ q.1) && decide (q.1 ≤ 10^7) && decide (q.1 < 3 * (q.2.1 + 1)^2) &&
    (abSet q.1 q.2.1).card == q.2.2

def tabOK (tbl : List (ℕ × ℕ × ℕ)) : Bool := tbl.all entOK

def hclOf (tbl : List (ℕ × ℕ × ℕ)) (D : ℕ) : ℕ :=
  match tbl.find? (fun q => q.1 == D) with
  | some q => q.2.2
  | none => 0

def covers (tbl : List (ℕ × ℕ × ℕ)) (L : List ℕ) : Bool :=
  L.all fun D => tbl.any fun q => q.1 == D

theorem entOK_sound {q : ℕ × ℕ × ℕ} (h : entOK q = true) : classBound q.1 = q.2.2 := by
  unfold entOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h3, h7⟩, hs⟩, hc⟩ := h
  rw [classBound_eq q.1 q.2.1 h3 h7 hs, hc]

theorem hcl_eq {tbl : List (ℕ × ℕ × ℕ)} (htab : tabOK tbl = true) {D : ℕ}
    (hD : tbl.any (fun q => q.1 == D) = true) : classBound D = hclOf tbl D := by
  unfold hclOf
  cases hf : tbl.find? (fun q => q.1 == D) with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨q, hq, hqD⟩ := List.any_eq_true.mp hD
    exact absurd hqD (hf q hq)
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqD : q.1 = D := by simpa using List.find?_some hf
    have := entOK_sound (List.all_eq_true.mp htab q hq)
    rw [← hqD, this]

theorem hcl_eq_all {tbl : List (ℕ × ℕ × ℕ)} (htab : tabOK tbl = true) {L : List ℕ}
    (hc : covers tbl L = true) : ∀ D ∈ L, classBound D = hclOf tbl D := fun D hD =>
  hcl_eq htab (List.all_eq_true.mp hc D hD)

end Paper60.FullScanWork.ClassTab69
