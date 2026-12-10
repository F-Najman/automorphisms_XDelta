import Paper60.CMScanTargets

/-! # OddOne

For an odd prime `p`, the local factor at exponent `e = 1` is
`Λ_p(1) = max 4 (2 + √p)`.  The allowed odd types at `e = 1` are `(0,false)`,
`(1,true)` and (only for `p > 3`) `(1,false)`, with values `4`, `2 + √p` and `2`. -/

namespace Paper60.CMScanWork.OddOne

open Paper60.CMScanSpec

theorem localSum_split_0 (p : ℕ) : localSum p 1 0 .split 0 = 4 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_split_1 (p : ℕ) : localSum p 1 0 .split 1 = 2 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_inert_0 (p : ℕ) : localSum p 1 0 .inert 0 = 2 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_inert_1 (p : ℕ) : localSum p 1 0 .inert 1 = 0 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_ram_0 (p : ℕ) : localSum p 1 1 .ram 0 = 1 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_ram_1 (p : ℕ) : localSum p 1 1 .ram 1 = 0 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]

theorem unram_0 (p : ℕ) : unram p 1 0 = 4 := by
  simp [unram, localSum_split_0, localSum_inert_0]
theorem unram_1 (p : ℕ) : unram p 1 1 = 2 := by
  simp [unram, localSum_split_1, localSum_inert_1]

theorem oddTerm_0_false (p : ℕ) : oddTerm p 1 0 false = 4 := by
  simp [oddTerm, unram_0, localSum_ram_1]
theorem oddTerm_1_true (p : ℕ) : oddTerm p 1 1 true = 2 + Real.sqrt p := by
  simp [oddTerm, unram_1, localSum_ram_0]
theorem oddTerm_1_false (p : ℕ) : oddTerm p 1 1 false = 2 := by
  simp [oddTerm, unram_1, localSum_ram_1]

theorem result : Paper60.CMScanSpec.Goal.OddOne := by
  intro p hp hp2
  have hsq : (0:ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  unfold lam
  simp only [hp2, ↓reduceIte]
  have h0 : max (2 + Real.sqrt p) 0 = 2 + Real.sqrt p := max_eq_left (by positivity)
  have h2 : max (2 + Real.sqrt p) (max 2 0) = 2 + Real.sqrt p := by
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 2)]
    exact max_eq_left (by linarith)
  by_cases h3 : 3 < p
  · simp only [oddTypes, h3, true_and, zero_lt_one, ↓reduceIte,
      Nat.sub_self, List.range_zero, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.map_cons, List.foldr_cons, List.foldr_nil,
      oddTerm_0_false, oddTerm_1_true, oddTerm_1_false, h2]
  · simp only [oddTypes, h3, and_true, zero_lt_one, ↓reduceIte,
      Nat.sub_self, List.range_zero, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.map_cons, List.foldr_cons, List.foldr_nil,
      oddTerm_0_false, oddTerm_1_true, h0]

end Paper60.CMScanWork.OddOne
