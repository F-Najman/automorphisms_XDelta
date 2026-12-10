import Paper60.FullScanTargets

/-! Stage `Product`: `log n + 2 ≤ 2 * ∏_{p | n} (1 + e_p log p / 2)`.
Proof: `log n = ∑ e_p log p` and `∏ (1 + a_p) ≥ 1 + ∑ a_p` for nonnegative `a_p`. -/
namespace Paper60.FullScanWork.Product
open scoped BigOperators

/-- Expanding a product of nonnegative increments: `1 + ∑ a ≤ ∏ (1 + a)`. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs
    nlinarith

/-- `log n = ∑_{p | n} e_p log p`. -/
theorem log_eq_sum (n : ℕ) (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have h : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  conv_lhs => rw [← h]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    have : (p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact pow_ne_zero _ this

theorem result : Paper60.FullScanSpec.Goal.Product := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  rw [log_eq_sum n hn0]
  have key := one_add_sum_le_prod_one_add n.primeFactors
    (fun p => (n.factorization p : ℝ) * Real.log p / 2) (by
      intro p _
      have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      positivity)
  rw [← Finset.sum_div] at key
  linarith

end Paper60.FullScanWork.Product
