import SectionEightCoverage

/-! # Explicit list of the possible remaining pairs for Theorem 1.1

Each entry gives a level, a bit mask for the residues of the subgroup,
and its cardinality. A row is retained when the certified tests used
here do not dispose of it. Stronger tests can still succeed on that row.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open Paper60.SectionEight SectionSeven IndependentWork.GenusEnumeration
open Paper60.GonalityBridge Paper60.Levels
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Kernel

def exceptionalIndex (n i : ℕ) : Prop :=
  (n = 37 ∧ (i = 1 ∨ i = 3)) ∨ (n = 63 ∧ (i = 1 ∨ i = 2)) ∨ (n = 108 ∧ i = 1)

instance (n i : ℕ) : Decidable (exceptionalIndex n i) := by
  unfold exceptionalIndex
  infer_instance

def coveredRows (n : ℕ) : Rows :=
  match records.find? (fun r => r.1 == n) with
  | none => if n ∈ smallLevels ∨ n ∈ eightUniform then (enumL n).filter (passing n) else []
  | some r => passed (decide (n ∈ traceLevels)) n r.2.1 r.2.2.1 (improve n r.2.1)

def candidatesAt (n : ℕ) : Rows :=
  let covered := coveredRows n
  (enumL n).filter fun e => genusTwoB n e.1 e.2 &&
    decide (¬ exceptionalIndex n (n.totient / e.2)) && decide (e ∉ covered)

def candidates : List (ℕ × ℕ × ℕ) :=
  leftLevels.flatMap fun n => (candidatesAt n).map (fun e => (n,e))

variable {n : ℕ} [NeZero n]

private def uniqueIndexB (N i : ℕ) : Bool :=
  (enumL N).all fun e => (enumL N).all fun d =>
    decide (N.totient / e.2 = i → N.totient / d.2 = i → e.1 = d.1)

private theorem eq_of_uniqueIndex {i : ℕ} (h1 : 13 ≤ n) (h2 : n ≤ 200)
    (hu : uniqueIndexB n i = true) (H G : Subgroup (ZMod n)ˣ)
    (hs : -1 ∈ H) (ht : -1 ∈ G) (hi : H.index = i) (hj : G.index = i) : H = G := by
  have hc := checkB_of_levelOK (levelOK_of_mem h1 h2)
  obtain ⟨e, he, hv, rfl⟩ := checkB_complete hc (by omega) H hs
  obtain ⟨d, hd, hw, rfl⟩ := checkB_complete hc (by omega) G ht
  rw [index_maskSub, ← checkB_size hc he] at hi
  rw [index_maskSub, ← checkB_size hc hd] at hj
  have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hu e he) d hd) hi hj
  ext u
  rw [mem_maskSub, mem_maskSub, hm]

theorem exceptionalIndex_iff (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H) :
    exceptionalIndex n H.index ↔ IsExceptionalLevel n H := by
  rw [isExceptionalLevel_iff]
  constructor
  · rintro (⟨rfl,h|h⟩ | ⟨rfl,h|h⟩ | ⟨rfl,h⟩)
    · exact .inl ⟨rfl,heq_of_eq (Subgroup.index_eq_one.mp h)⟩
    · exact .inr (.inr (.inr (.inl ⟨rfl,heq_of_eq (eq_of_uniqueIndex (by decide)
        (by decide) (by decide +kernel) H delta37 hs neg_one_mem_delta37 h delta37_index)⟩)))
    · exact .inr (.inl ⟨rfl,heq_of_eq (Subgroup.index_eq_one.mp h)⟩)
    · exact .inr (.inr (.inr (.inr ⟨rfl,heq_of_eq (eq_of_uniqueIndex (by decide)
        (by decide) (by decide +kernel) H delta63 hs neg_one_mem_delta63 h delta63_index)⟩)))
    · exact .inr (.inr (.inl ⟨rfl,heq_of_eq (Subgroup.index_eq_one.mp h)⟩))
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    all_goals rw [eq_of_heq h]
    all_goals simp [exceptionalIndex, delta37_index, delta63_index]

private theorem full_of_point (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H)
    (hp : pointCountBound n H.index)
    (hc : 2 * Module.finrank ℂ (cmSubspaceDelta n H) + 1 < Analytic.genus (gammaDelta n H)) :
    passesFull H := by
  obtain ⟨ha,hb⟩ := leastMissingPrime_spec (NeZero.ne n)
  exact ⟨_,ha,hb,Or.inl ⟨hc,Or.inl (strict_gammaDelta_of_pointCount H hs hp)⟩⟩

/-- All the local character checks are independent of the last point-count filter. -/
private theorem certified_for_trace (r : Record) (hr : r ∈ records) (flag : Bool) :
    ∃ k, certified flag r.1 r.2.1 r.2.2.1 k (improve r.1 r.2.1) = true := by
  have hc := List.all_eq_true.mp checked r hr
  refine ⟨(passed flag r.1 r.2.1 r.2.2.1 (improve r.1 r.2.1)).length, ?_⟩
  simp only [checkRow, certified, Bool.and_eq_true, beq_iff_eq] at hc ⊢
  exact ⟨hc.1,trivial⟩

theorem full_of_covered (h1 : 13 ≤ n) (h2 : n ≤ 200) {e : ℕ × ℕ}
    (hv : validB n e.1 = true) (he : e ∈ coveredRows n) : passesFull (maskSub e.1 hv) := by
  have hs := neg_one_mem_maskSub hv
  unfold coveredRows at he
  split at he
  · split at he
    · next hu =>
      obtain ⟨hm,hp⟩ := List.mem_filter.mp he
      simp only [passing, Bool.and_eq_true, decide_eq_true_eq] at hp
      apply full_of_point _ hs
      · rw [index_maskSub, ← checkB_size (checkB_of_levelOK (levelOK_of_mem h1 h2)) hm]
        exact hp.1
      · rcases hu with hu | hu
        · exact cm_small n hu _ hs
        · exact cm_eightUniform _ hs hu
    · simp at he
  · next r hr =>
    have hn : r.1 = n := by
      have hu := List.find?_some hr
      exact beq_iff_eq.mp hu
    obtain ⟨k,hk⟩ := certified_for_trace r (List.mem_of_find?_eq_some hr) (decide (n ∈ traceLevels))
    rw [hn] at hk
    obtain ⟨_,_,hp,hc⟩ := passes_of_mem h1 h2 (improve_sound _) hk ⟨e,he⟩
    rcases hp with ht | hp
    · obtain ⟨p,hp,hg,ht⟩ := trace_levels (of_decide_eq_true ht)
      exact ⟨p,hp,hg,Or.inl ⟨hc,Or.inr ht⟩⟩
    · exact full_of_point _ hs hp hc

#print axioms exceptionalIndex_iff
#print axioms full_of_covered

end Paper60.OggPort.Scan
