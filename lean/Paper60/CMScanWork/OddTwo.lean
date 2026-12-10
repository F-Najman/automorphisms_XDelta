import Paper60.CMScanTargets

/-! # OddTwo

For an odd prime `p`, the local factor at exponent `e = 2` is
`Λ_p(2) = p + 5 + 3√p`.  The allowed odd types at `e = 2` are `(0,false)`,
`(1,true)`, `(1,false)` (only for `p > 3`) and `(2,false)`, with values
`p + 8 + √p`, `p + 5 + 3√p`, `p + 5 + √p` and `2`.  The maximum is
`p + 5 + 3√p` because `2√p ≥ 3` for `p ≥ 3`. -/

namespace Paper60.CMScanWork.OddTwo

open Paper60.CMScanSpec

theorem localSum_split_0 (p : ℕ) (hp : 1 ≤ p) : localSum p 2 0 .split 0 = p + 8 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]; omega
theorem localSum_split_1 (p : ℕ) (hp : 1 ≤ p) : localSum p 2 0 .split 1 = p + 5 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]; omega
theorem localSum_split_2 (p : ℕ) : localSum p 2 0 .split 2 = 2 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_inert_0 (p : ℕ) : localSum p 2 0 .inert 0 = p + 4 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]; omega
theorem localSum_inert_1 (p : ℕ) : localSum p 2 0 .inert 1 = p + 1 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_inert_2 (p : ℕ) : localSum p 2 0 .inert 2 = 0 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_ram_0 (p : ℕ) : localSum p 2 1 .ram 0 = 3 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_ram_1 (p : ℕ) : localSum p 2 1 .ram 1 = 1 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]
theorem localSum_ram_2 (p : ℕ) : localSum p 2 1 .ram 2 = 0 := by
  simp [localSum, Finset.sum_range_succ, rho, CMScanSpec.multiplicity]

theorem unram_0 (p : ℕ) (hp : 1 ≤ p) : unram p 2 0 = p + 8 := by
  simp only [unram, localSum_split_0 p hp, localSum_inert_0]; omega
theorem unram_1 (p : ℕ) (hp : 1 ≤ p) : unram p 2 1 = p + 5 := by
  simp only [unram, localSum_split_1 p hp, localSum_inert_1]; omega
theorem unram_2 (p : ℕ) : unram p 2 2 = 2 := by
  simp [unram, localSum_split_2, localSum_inert_2]

theorem oddTerm_0_false (p : ℕ) (hp : 1 ≤ p) :
    oddTerm p 2 0 false = p + 8 + Real.sqrt p := by
  simp [oddTerm, unram_0 p hp, localSum_ram_1]
theorem oddTerm_1_true (p : ℕ) (hp : 1 ≤ p) :
    oddTerm p 2 1 true = p + 5 + 3 * Real.sqrt p := by
  simp [oddTerm, unram_1 p hp, localSum_ram_0]; ring
theorem oddTerm_1_false (p : ℕ) (hp : 1 ≤ p) :
    oddTerm p 2 1 false = p + 5 + Real.sqrt p := by
  simp [oddTerm, unram_1 p hp, localSum_ram_1]
theorem oddTerm_2_false (p : ℕ) : oddTerm p 2 2 false = 2 := by
  simp [oddTerm, unram_2, localSum_ram_2]

/-- Certified square-root comparison: `3 ≤ 2√p` once `3 ≤ p`. -/
theorem three_le_two_sqrt (p : ℕ) (hp : 3 ≤ p) : (3:ℝ) ≤ 2 * Real.sqrt p := by
  have h : (3/2:ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (3:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  linarith

theorem result : Paper60.CMScanSpec.Goal.OddTwo := by
  intro p hp hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · exact absurd (by omega : p = 2) hp2
    · exact h
  have hp1 : 1 ≤ p := by omega
  have hsq : (0:ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  have h32 := three_le_two_sqrt p hp3
  have hpR : (0:ℝ) ≤ p := Nat.cast_nonneg p
  unfold lam
  simp only [hp2, ↓reduceIte]
  have hoddTypes : oddTypes p 2 =
      [(0,false), (1,true)] ++ (if 3 < p then [(1,false)] else []) ++ [(2,false)] := by
    simp [oddTypes]
  rw [hoddTypes]
  by_cases h3 : 3 < p
  · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil,
      oddTerm_0_false p hp1, oddTerm_1_true p hp1, oddTerm_1_false p hp1, oddTerm_2_false]
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 2),
      max_eq_left (by linarith : (2:ℝ) ≤ p + 5 + Real.sqrt p),
      max_eq_left (by linarith : (p:ℝ) + 5 + Real.sqrt p ≤ p + 5 + 3 * Real.sqrt p),
      max_eq_right (by linarith : (p:ℝ) + 8 + Real.sqrt p ≤ p + 5 + 3 * Real.sqrt p)]
  · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil,
      oddTerm_0_false p hp1, oddTerm_1_true p hp1, oddTerm_2_false]
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 2),
      max_eq_left (by linarith : (2:ℝ) ≤ p + 5 + 3 * Real.sqrt p),
      max_eq_right (by linarith : (p:ℝ) + 8 + Real.sqrt p ≤ p + 5 + 3 * Real.sqrt p)]

end Paper60.CMScanWork.OddTwo
