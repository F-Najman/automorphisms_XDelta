import PDLevel4608
import RMSec7G4608Gen

/-! # The two subgroups failing the Proposition 6.10 test at level 4608

The verified census in `PDLevel4608` covers every signed subgroup. We test its
rows for failure, then use `RMSec7G4608Gen` to identify the two masks with
the subgroups given by generators. This is the subgroup and genus assertion
of §7 following Proposition 7.1. The sharper CM bounds are separate.
-/

set_option autoImplicit false

namespace Paper60.RMSec7
open Paper60.IndependentWork.GenusEnumeration Paper60.OggPort.Scan.Exact
open Level4608 (censusRows census_verified)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem rows_data :
    (censusRows.all fun r => !failureB 1536 censusRows r ||
      (r.mask == mask4608a || r.mask == mask4608b)) = true ∧
    (censusRows.any fun r => failureB 1536 censusRows r && r.mask == mask4608a) = true ∧
    (censusRows.any fun r => failureB 1536 censusRows r && r.mask == mask4608b) = true := by
  decide +kernel

private theorem group_eq {l : List Row} (c : Census 4608 l) (i : Census.Index l) {m : ℕ}
    (hv : validB 4608 m = true) (h : i.val.mask = m) : Census.group c i = maskSub m hv := by
  unfold Census.group
  subst h
  rfl

set_option maxRecDepth 100000 in
/-- **The failures of Prop. 6.10 at 4608 are exactly the two subgroups of index 2 and genus 1409.** -/
theorem fails_4608_iff (Δ : Subgroup (ZMod 4608)ˣ) :
    Fails Δ ↔ Δ = maskSub mask4608a valid4608a ∨ Δ = maskSub mask4608b valid4608b := by
  obtain ⟨c, hphi⟩ := census_verified
  obtain ⟨hall, hanyA, hanyB⟩ := rows_data
  have hfail : ∀ i : Census.Index censusRows,
      Fails (Census.group c.toCensus i) ↔ failureB 1536 censusRows i.val = true := by
    intro i
    rw [c.failure_iff i, hphi]
  constructor
  · intro hf
    obtain ⟨i, rfl⟩ := Census.complete c.toCensus Δ hf.1
    have hb := (hfail i).mp hf
    have := List.all_eq_true.mp hall i.val i.property
    rw [hb] at this
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact Or.inl (group_eq c.toCensus i valid4608a h)
    · exact Or.inr (group_eq c.toCensus i valid4608b h)
  · rintro (rfl | rfl)
    · obtain ⟨r, hr, hx⟩ := List.any_eq_true.mp hanyA
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      rw [← group_eq c.toCensus ⟨r, hr⟩ valid4608a hx.2]
      exact (hfail ⟨r, hr⟩).mpr hx.1
    · obtain ⟨r, hr, hx⟩ := List.any_eq_true.mp hanyB
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      rw [← group_eq c.toCensus ⟨r, hr⟩ valid4608b hx.2]
      exact (hfail ⟨r, hr⟩).mpr hx.1

/-- Identification by the generators in the two original computation records. -/
theorem fails_4608_generators (Δ : Subgroup (ZMod 4608)ˣ) :
    Fails Δ ↔
      Δ = gen3 (ZMod.unitOfCoprime 1787 (by norm_num)) (ZMod.unitOfCoprime 2303 (by norm_num)) ∨
      Δ = gen3 (ZMod.unitOfCoprime 5 (by norm_num)) (ZMod.unitOfCoprime 2303 (by norm_num)) := by
  rw [fails_4608_iff, subgroup_4608_a.1, subgroup_4608_b.1]

/-- Every failure at 4608 has the index and genus used in §7. -/
theorem fails_4608_index_genus {Δ : Subgroup (ZMod 4608)ˣ} (hf : Fails Δ) :
    Δ.index = 2 ∧ Analytic.genus (gammaDelta 4608 Δ) = 1409 := by
  rcases (fails_4608_generators Δ).mp hf with rfl | rfl
  · exact subgroup_4608_a.2
  · exact subgroup_4608_b.2

#print axioms Paper60.OggPort.Scan.Exact.Level4608.census_verified
#print axioms fails_4608_iff
#print axioms fails_4608_generators
#print axioms fails_4608_index_genus

end Paper60.RMSec7
