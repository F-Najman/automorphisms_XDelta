import CheckDeltaWeight
import CheckDeltaUnique

/-! # A single positive contribution to the subgroup sum -/

namespace Paper60.OggPort.Scan

open scoped Classical

/-- If at most one summand is positive, a fixed negative summand that
outweighs any one contribution makes the entire sum strictly negative. -/
theorem sum_single_neg {ι : Type} [Fintype ι] (f : ι → ℤ) (i : ι) (hi : f i < 0)
    (hpair : ∀ j, f i + f j < 0) (hone : ∀ j k, 0 < f j → 0 < f k → j = k) :
    ∑ j, f j < 0 := by
  by_cases h : ∃ j, 0 < f j
  · obtain ⟨j, hj⟩ := h
    have hij : i ≠ j := by rintro rfl; omega
    have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f hj',
      ← add_assoc]
    refine add_neg_of_neg_of_nonpos (hpair j) (Finset.sum_nonpos fun k hk ↦ ?_)
    exact le_of_not_gt fun hk' ↦ (Finset.mem_erase.mp hk).1 (hone k j hk' hj)
  · push Not at h
    exact Finset.sum_neg' (fun j _ ↦ h j) ⟨i, Finset.mem_univ _, hi⟩

#print axioms sum_single_neg

end Paper60.OggPort.Scan
