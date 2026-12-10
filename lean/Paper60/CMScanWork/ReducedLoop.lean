import Paper60.CMScanTargets

/-! # ReducedLoop: the bounded C loops enumerate exactly the reduced forms of one bucket

For `3 ≤ D ≤ H`, the triples `(a, b, c)` emitted by the loops
`1 ≤ a ≤ ⌊√⌊H/3⌋⌋`, `1 - a ≤ b ≤ a`, `a ≤ c ≤ ⌊(H + b²)/(4a)⌋` (with the boundary filter
`a ≠ c ∨ 0 ≤ b` and `3 ≤ 4ac - b²`) and having `4ac - b² = D` are precisely the reduced forms of
discriminant `-D`. The cutoff `H` stays symbolic. -/

namespace Paper60.CMScanWork.ReducedLoop

open TauCeti Paper60.CMScanSpec

/-- Membership in the emitted set, unfolded to the loop inequalities. -/
theorem mem_emitted_iff (H : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ emitted H ↔
      (1 ≤ a ∧ a ≤ ((H / 3).sqrt : ℤ)) ∧ (1 - a ≤ b ∧ b ≤ a) ∧
        (a ≤ c ∧ c ≤ ((H : ℤ) + b * b) / (4 * a)) ∧ (a ≠ c ∨ 0 ≤ b) ∧ 3 ≤ 4 * a * c - b * b := by
  simp only [emitted, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, c', ⟨hc, hne, h3⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, hne, h3⟩
  · rintro ⟨ha, hb, hc, hne, h3⟩
    exact ⟨a, ha, b, hb, c, ⟨hc, hne, h3⟩, rfl, rfl, rfl⟩

/-- Membership in a bucket, unfolded. -/
theorem mem_bucket_iff (H D : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ bucket H D ↔ (a, b, c) ∈ emitted H ∧ 4 * a * c - b * b = (D : ℤ) := by
  simp only [bucket, Finset.mem_filter]

/-- The integer-square-root bound for the outer loop: `a ≤ ⌊√⌊H/3⌋⌋` iff `3 a² ≤ H`
(for `0 ≤ a`). -/
theorem le_sqrt_div_three_iff (H : ℕ) {a : ℤ} (ha : 0 ≤ a) :
    a ≤ ((H / 3).sqrt : ℤ) ↔ 3 * (a * a) ≤ (H : ℤ) := by
  lift a to ℕ using ha
  rw [Nat.cast_le, Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num)]
  constructor
  · intro h
    have h' : 3 * (a * a) ≤ H := by linarith
    exact_mod_cast h'
  · intro h
    have h' : 3 * (a * a) ≤ H := by exact_mod_cast h
    linarith

/-- The integer-division bound for the inner loop: `c ≤ ⌊(H + b²)/(4a)⌋` iff `4ac ≤ H + b²`
(for `0 < a`). -/
theorem le_div_iff (H : ℕ) {a b c : ℤ} (ha : 0 < a) :
    c ≤ ((H : ℤ) + b * b) / (4 * a) ↔ 4 * a * c ≤ (H : ℤ) + b * b := by
  rw [Int.le_ediv_iff_mul_le (by positivity), mul_comm c]

theorem result : Goal.ReducedLoop := by
  intro H D hD hDH f
  obtain ⟨a, b, c⟩ := f
  have hD0 : D ≠ 0 := by omega
  have hDH' : (D : ℤ) ≤ H := by exact_mod_cast hDH
  have hD3 : (3 : ℤ) ≤ D := by exact_mod_cast hD
  rw [mem_bucket_iff, mem_emitted_iff, mem_reducedForms hD0, isReducedForm_iff,
    BinaryQuadraticForm.discrim_def]
  simp only [discrim]
  constructor
  · rintro ⟨⟨⟨ha1, -⟩, ⟨hb1, hb2⟩, ⟨hac, -⟩, hne, -⟩, hdisc⟩
    refine ⟨by linear_combination -hdisc, abs_le.2 ⟨by omega, hb2⟩, hac, ?_⟩
    rintro (h | h)
    · rcases (abs_eq (by omega : (0 : ℤ) ≤ a)).1 h with h' | h' <;> omega
    · rcases hne with hne | hne
      · exact absurd h hne
      · exact hne
  · rintro ⟨hdisc, hb, hac, hbd⟩
    have hdisc' : 4 * a * c - b * b = (D : ℤ) := by linear_combination -hdisc
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    have ha : 0 < a := by
      by_contra h
      rw [not_lt] at h
      have hb0 : b = 0 := by omega
      subst hb0
      have ha0 : a = 0 := by omega
      subst ha0
      omega
    have hb1' : 1 - a ≤ b := by
      by_contra h
      have hbneg : b = -a := by omega
      have := hbd (Or.inl (by rw [hbneg, abs_neg, abs_of_pos ha]))
      omega
    have h3a : 3 * (a * a) ≤ (H : ℤ) := by
      have : a * a ≤ a * c := by nlinarith
      nlinarith
    refine ⟨⟨⟨by omega, (le_sqrt_div_three_iff H ha.le).2 h3a⟩, ⟨hb1', hb2⟩,
      ⟨hac, (le_div_iff H ha).2 (by linarith)⟩, ?_, by linarith⟩, hdisc'⟩
    by_cases h : a = c
    · exact Or.inr (hbd (Or.inr h))
    · exact Or.inl h

end Paper60.CMScanWork.ReducedLoop
