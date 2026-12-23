import Paper60.SectionSeven.LargeLevels
import Paper60.IndependentWork.GenusEnumeration.Result

/-!
# Point-count coverage in the small-level scan

The enumeration is over actual signed subgroups, with the genus and index
of each subgroup verified by the genus enumeration of Section 8.
-/

namespace Paper60.SectionEight

open IndependentWork.GenusEnumeration SectionSeven

def passing (N : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (pointCountBound N (N.totient / e.2)) && genusTwoB N e.1 e.2

def passingCount (N : ℕ) : ℕ :=
  ((enumL N).filter (passing N)).length

noncomputable def signedPassingCount (N : ℕ) : ℕ :=
  Nat.card {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
    (∃ _ : (gammaDelta N Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta N Δ)) ∧
      pointCountBound N Δ.index}

theorem signedPassingCount_eq {N : ℕ} (h1 : 13 ≤ N) (h2 : N ≤ 200) :
    signedPassingCount N = passingCount N := by
  let : NeZero N := ⟨by omega⟩
  have hc := checkB_of_levelOK (levelOK_of_mem h1 h2)
  have hnd := (checkB_nodup hc).filter (passing N)
  let l := (enumL N).filter (passing N)
  have hmem {e : ℕ × ℕ} : e ∈ l ↔ e ∈ enumL N ∧
      pointCountBound N (N.totient / e.2) ∧ genusTwoB N e.1 e.2 = true := by
    simp [l, List.mem_filter, passing]
  have hcard : Nat.card {e // e ∈ l} = l.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => List.mem_toFinset.symm)
  change _ = l.length
  rw [← hcard]
  symm
  let F : {e // e ∈ l} → {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
      (∃ _ : (gammaDelta N Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta N Δ)) ∧
      pointCountBound N Δ.index} := fun e =>
    ⟨maskSub e.1.1 (checkB_valid hc (hmem.mp e.2).1), neg_one_mem_maskSub _,
      ⟨inferInstance, by
        rw [two_le_genus_maskSub_iff, ← checkB_size hc (hmem.mp e.2).1]
        exact (hmem.mp e.2).2.2⟩, by
      rw [index_maskSub, ← checkB_size hc (hmem.mp e.2).1]
      exact (hmem.mp e.2).2.1⟩
  refine Nat.card_eq_of_bijective F ⟨fun e e' hee => ?_, fun Δ => ?_⟩
  · have he := maskSub_injective _ _ (congrArg Subtype.val hee)
    have hs : e.1.2 = e'.1.2 := by
      rw [checkB_size hc (hmem.mp e.2).1, checkB_size hc (hmem.mp e'.2).1, he]
    exact Subtype.ext (Prod.ext he hs)
  · obtain ⟨e, he, hv, heq⟩ := checkB_complete hc (by omega) Δ.1 Δ.2.1
    have hg : 2 ≤ Analytic.genus (gammaDelta N Δ.1) := Δ.2.2.1.choose_spec
    have hp := Δ.2.2.2
    rw [← heq, two_le_genus_maskSub_iff, ← checkB_size hc he] at hg
    rw [← heq, index_maskSub, ← checkB_size hc he] at hp
    exact ⟨⟨e, hmem.mpr ⟨he, hp, hg⟩⟩, Subtype.ext heq⟩

/-- Per-level counts ordered from 13 to 200. -/
def passingTable : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 2, 0, 1, 1,
    2, 1, 1, 0, 2, 1, 2, 2, 2, 1, 2, 4, 3, 2, 1, 0, 4, 1, 6, 2, 8, 1, 2, 2, 2, 3, 2, 1, 5, 3, 4,
    3, 5, 2, 2, 11, 2, 4, 1, 4, 10, 2, 4, 6, 3, 1, 12, 2, 6, 1, 6, 4, 7, 3, 6, 4, 4, 2, 2, 12, 15,
    2, 1, 3, 5, 4, 7, 12, 6, 3, 4, 4, 16, 1, 8, 8, 3, 6, 6, 6, 4, 6, 5, 4, 6, 15, 3, 6, 18, 3, 8,
    10, 4, 2, 3, 15, 3, 3, 10, 11, 12, 7, 7, 7, 2, 3, 5, 11, 9, 7, 11, 12, 6, 3, 5, 21, 7, 3, 4,
    7, 15, 1, 1, 24, 7, 13, 19, 7, 2, 4, 11, 15, 3, 5, 1, 11, 11, 17, 11, 9, 23, 6, 9, 3, 19, 8,
    3, 10, 11, 9, 29, 7, 5, 6, 5, 15]

def passingOK (N : ℕ) : Bool := passingCount N == passingTable.getD (N - 13) 0

private theorem passingOK_of_chunk {a k N : ℕ} (h : (List.range' a k).all passingOK = true)
    (h1 : a ≤ N) (h2 : N < a + k) : passingOK N = true :=
  List.all_eq_true.mp h N (List.mem_range'_1.mpr ⟨h1, h2⟩)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem passingOK_13_90 : (List.range' 13 78).all passingOK = true := by decide +kernel
private theorem passingOK_91_120 : (List.range' 91 30).all passingOK = true := by decide +kernel
private theorem passingOK_121_140 : (List.range' 121 20).all passingOK = true := by decide +kernel
private theorem passingOK_141_155 : (List.range' 141 15).all passingOK = true := by decide +kernel
private theorem passingOK_156_170 : (List.range' 156 15).all passingOK = true := by decide +kernel
private theorem passingOK_171_180 : (List.range' 171 10).all passingOK = true := by decide +kernel
private theorem passingOK_181_190 : (List.range' 181 10).all passingOK = true := by decide +kernel
private theorem passingOK_191_200 : (List.range' 191 10).all passingOK = true := by decide +kernel

/-- **The certificate holds at every level `13 ≤ N ≤ 200`.** -/
private theorem passingOK_of_mem {N : ℕ} (h1 : 13 ≤ N) (h2 : N ≤ 200) : passingOK N = true := by
  by_cases a : N < 91
  · exact passingOK_of_chunk passingOK_13_90 h1 (by omega)
  by_cases b : N < 121
  · exact passingOK_of_chunk passingOK_91_120 (by omega) (by omega)
  by_cases c : N < 141
  · exact passingOK_of_chunk passingOK_121_140 (by omega) (by omega)
  by_cases d : N < 156
  · exact passingOK_of_chunk passingOK_141_155 (by omega) (by omega)
  by_cases e : N < 171
  · exact passingOK_of_chunk passingOK_156_170 (by omega) (by omega)
  by_cases f : N < 181
  · exact passingOK_of_chunk passingOK_171_180 (by omega) (by omega)
  by_cases g : N < 191
  · exact passingOK_of_chunk passingOK_181_190 (by omega) (by omega)
  · exact passingOK_of_chunk passingOK_191_200 (by omega) (by omega)


theorem signedPassingCount_eq_table {N : ℕ} (h1 : 13 ≤ N) (h2 : N ≤ 200) :
    signedPassingCount N = passingTable.getD (N - 13) 0 := by
  rw [signedPassingCount_eq h1 h2]
  exact beq_iff_eq.mp (passingOK_of_mem h1 h2)

/-- Exactly 978 of the 1449 curves pass the least-prime point-count test.
This counts only one of the numerical tests in Proposition 4.1. -/
theorem pointCount_coverage :
    (∑ N ∈ Finset.Icc 13 200, genusTwoCount N) = 1449 ∧
    (∑ N ∈ Finset.Icc 13 200, signedPassingCount N) = 978 := by
  refine ⟨result, ?_⟩
  have h : (∑ N ∈ Finset.Icc 13 200, passingTable.getD (N - 13) 0) = 978 := by
    decide +kernel
  rw [← h]
  exact Finset.sum_congr rfl fun _ hn =>
    signedPassingCount_eq_table (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

end Paper60.SectionEight
