import SectionEightPairs

/-! # Reduction of Theorem 1.1 to 210 specified subgroups

The first implication checks eligibility of each of the 210 rows.
For the converse every residual subgroup is proved to occur in the list.
Neither implication requires reproducing the manuscript's numerical scan.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionEight
open IndependentWork.GenusEnumeration

namespace Scan

variable {n : ℕ} [NeZero n] {m s : ℕ}

theorem mem_remainingPairs_iff :
    (n,m,s) ∈ remainingPairs ↔ n ∈ leftLevels ∧ (m,s) ∈ candidatesAt n := by
  rw [remainingPairs_eq, candidates, List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨e,he,h⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨hk,he⟩
  · rintro ⟨h,h'⟩
    exact ⟨n,h,List.mem_map.mpr ⟨(m,s),h',rfl⟩⟩

theorem eligible_remaining (h : (n,m,s) ∈ remainingPairs) :
    13 ≤ n ∧ n ≤ 200 ∧ ∃ hv : validB n m = true,
      -1 ∈ maskSub m hv ∧ Nat.card (maskSub m hv) = s ∧
      2 ≤ Analytic.genus (gammaDelta n (maskSub m hv)) ∧ ¬ IsExceptionalLevel n (maskSub m hv) := by
  obtain ⟨hm,he⟩ := mem_remainingPairs_iff.mp h
  obtain ⟨h1,h2⟩ := List.mem_range'_1.mp (List.mem_filter.mp hm).1
  have h3 : n ≤ 200 := by omega
  have hc := checkB_of_levelOK (levelOK_of_mem h1 h3)
  obtain ⟨he,hp⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hv := checkB_valid hc he
  have hs := neg_one_mem_maskSub hv
  have hz : s = sizeB n m := checkB_size hc he
  refine ⟨h1,h3,hv,hs,(card_maskSub m hv).trans hz.symm,?_,?_⟩
  · rw [two_le_genus_maskSub_iff, ← hz]
    exact hp.1.1
  · rw [← exceptionalIndex_iff _ hs, index_maskSub, ← hz]
    exact hp.1.2

theorem residual_listed (h1 : 13 ≤ n) (h2 : n ≤ 200) (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H)
    (hg : 2 ≤ Analytic.genus (gammaDelta n H)) (hr : residual n H) :
    ∃ m s, (n,m,s) ∈ remainingPairs ∧ ∃ hv : validB n m = true, maskSub m hv = H := by
  have hl := residual_mem h1 h2 H hs hg hr
  have hc := checkB_of_levelOK (levelOK_of_mem h1 h2)
  obtain ⟨⟨m,s⟩,he,hv,rfl⟩ := checkB_complete hc (by omega) H hs
  have hz : s = sizeB n m := checkB_size hc he
  refine ⟨m,s,mem_remainingPairs_iff.mpr ⟨hl, List.mem_filter.mpr ⟨he,?_⟩⟩,hv,rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,fun h => hr.2 (full_of_covered h1 h2 hv h)⟩
  · rw [two_le_genus_maskSub_iff, ← hz] at hg
    exact hg
  · have hn := hr.1
    rw [← exceptionalIndex_iff _ hs, index_maskSub, ← hz] at hn
    exact hn

#print axioms eligible_remaining
#print axioms residual_listed

end Scan

local notation "ℚbar" => AlgebraicClosure ℚ

/-- Prove modularity on the explicit list at a single embedding. -/
def ListExclusion (ι : ℚbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n m s : ℕ) [NeZero n], (n,m,s) ∈ Scan.remainingPairs →
    ∀ (hv : validB n m = true) a, IsFourierModular n (maskSub m hv) ι a

theorem theorem11_iff_list (ι : ℚbar →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ ListExclusion ι := by
  constructor
  · intro h n m s _ hmem hv
    obtain ⟨h1,h2,_,hs,_,hg,he⟩ := Scan.eligible_remaining hmem
    apply (theorem11_iff_small ι).mp h n (maskSub m hv) h1 h2 hs _ he
    rwa [genusFF_eq_analyticGenus]
  · intro h
    apply (theorem11_iff_residual ι).mpr
    intro n _ H h1 h2 hs hg he hf
    rw [genusFF_eq_analyticGenus] at hg
    obtain ⟨m,s,hm,hv,rfl⟩ := Scan.residual_listed h1 h2 H hs hg ⟨he,hf⟩
    exact h n m s hm hv

#print axioms theorem11_iff_list
end Paper60.OggPort
