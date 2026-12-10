import Paper60.CMScanTargets

/-! # SplitDominates

For every prime `p`, exponent `e` and cutoff `s`, the unramified local sum for the split
type dominates the one for the inert type.

Proof idea: inert multiplicities vanish for `j ≥ 1`, so the inert sum is a single sum over
`i` of the `j = 0` terms.  For `i = 0` the inert and split `j = 0` terms coincide.  For row
`i + 1` the inert term exceeds the split `j = 0` term by `2 p^i (m+1)` (where
`e = 2i+2+m`), and this excess is paid for by the split terms `(i, j=1)` and `(i, j=2)`,
which are used for no other row (uses `p ≤ 2(p-1)`, i.e. `2 ≤ p`). -/

namespace Paper60.CMScanWork.SplitDominates

open Paper60.CMScanSpec

/-- The summand of `localSum`. -/
def summand (p e δ : ℕ) (t : Splitting) (s i j : ℕ) : ℕ :=
  if δ+2*i+j ≤ e ∧ s ≤ i+j then rho p i t * multiplicity j t * (e-δ-2*i-j+1) else 0

theorem localSum_eq (p e δ : ℕ) (t : Splitting) (s : ℕ) :
    localSum p e δ t s =
      ∑ i ∈ Finset.range (e/2+1), ∑ j ∈ Finset.range (e+1), summand p e δ t s i j := rfl

/-- Inert rows only have a `j = 0` contribution. -/
theorem inert_row (p e s i : ℕ) :
    ∑ j ∈ Finset.range (e+1), summand p e 0 .inert s i j = summand p e 0 .inert s i 0 := by
  apply Finset.sum_eq_single
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [summand, Paper60.CMScanSpec.multiplicity]
  · intro h; simp at h

/-- Split rows: separate the `j = 0` term. -/
theorem split_row (p e s i : ℕ) :
    ∑ j ∈ Finset.range (e+1), summand p e 0 .split s i j =
      summand p e 0 .split s i 0 + ∑ j ∈ Finset.range e, summand p e 0 .split s i (j+1) := by
  rw [Finset.sum_range_succ']; ring

/-- The remainder of a split row contains the `j = 1` and `j = 2` terms. -/
theorem rest_ge (p e s i : ℕ) (he : 2 ≤ e) :
    summand p e 0 .split s i 1 + summand p e 0 .split s i 2 ≤
      ∑ j ∈ Finset.range e, summand p e 0 .split s i (j+1) := by
  calc summand p e 0 .split s i 1 + summand p e 0 .split s i 2
      = ∑ j ∈ ({0, 1} : Finset ℕ), summand p e 0 .split s i (j+1) :=
        by rw [Finset.sum_pair (show (0:ℕ) ≠ 1 by norm_num)]
    _ ≤ ∑ j ∈ Finset.range e, summand p e 0 .split s i (j+1) :=
        Finset.sum_le_sum_of_subset (by intro j hj; simp at hj ⊢; omega)

/-- Row `0`: the inert and split terms coincide. -/
theorem base (p e s : ℕ) : summand p e 0 .inert s 0 0 ≤ summand p e 0 .split s 0 0 :=
  le_of_eq (by simp [summand, rho, Paper60.CMScanSpec.multiplicity])

/-- Row `i+1`: the inert excess is paid for by the split terms `(i,1)` and `(i,2)`. -/
theorem key (p e s i : ℕ) (hp : 2 ≤ p) (hi : 2*(i+1) ≤ e) :
    summand p e 0 .inert s (i+1) 0 ≤
      summand p e 0 .split s (i+1) 0 +
        (summand p e 0 .split s i 1 + summand p e 0 .split s i 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, e = 2*i+2+m := ⟨e-2*i-2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q+2 := ⟨p-2, by omega⟩
  by_cases hs : s ≤ i+1
  · have h1 : 0+2*(i+1)+0 ≤ 2*i+2+m ∧ s ≤ i+1+0 := ⟨by omega, by omega⟩
    have h2 : 0+2*i+1 ≤ 2*i+2+m ∧ s ≤ i+1 := ⟨by omega, by omega⟩
    have h3 : 0+2*i+2 ≤ 2*i+2+m ∧ s ≤ i+2 := ⟨by omega, by omega⟩
    unfold summand
    rw [if_pos h1, if_pos h1, if_pos h2, if_pos h3]
    have e1 : 2*i+2+m-0-2*(i+1)-0+1 = m+1 := by omega
    have e2 : 2*i+2+m-0-2*i-1+1 = m+2 := by omega
    have e3 : 2*i+2+m-0-2*i-2+1 = m+1 := by omega
    have e4 : q+2-1 = q+1 := by omega
    have m0s : Paper60.CMScanSpec.multiplicity 0 .split = 1 := rfl
    have m0i : Paper60.CMScanSpec.multiplicity 0 .inert = 1 := rfl
    have m1 : Paper60.CMScanSpec.multiplicity 1 .split = 2 := rfl
    have m2 : Paper60.CMScanSpec.multiplicity 2 .split = 2 := rfl
    rw [e1, e2, e3, m0s, m0i, m1, m2]
    cases i with
    | zero =>
      simp only [rho, e4]
      nlinarith
    | succ k =>
      simp only [rho, e4, pow_succ]
      nlinarith [Nat.zero_le ((q+2)^k*q*m), Nat.zero_le ((q+2)^k*q),
        Nat.zero_le ((q+2)^k), Nat.zero_le ((q+2)^k*m)]
  · have hn : ¬ (0+2*(i+1)+0 ≤ 2*i+2+m ∧ s ≤ i+1+0) := by omega
    unfold summand
    rw [ite_cond_eq_false _ _ (eq_false hn)]
    exact Nat.zero_le _

theorem splitDominates (p e s : ℕ) (hp : 2 ≤ p) :
    localSum p e 0 .inert s ≤ localSum p e 0 .split s := by
  rw [localSum_eq, localSum_eq]
  simp_rw [inert_row, split_row]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun i => summand p e 0 .inert s i 0),
    Finset.sum_range_succ' (fun i => summand p e 0 .split s i 0)]
  have hR : ∑ i ∈ Finset.range (e/2), ∑ j ∈ Finset.range e, summand p e 0 .split s i (j+1) ≤
      ∑ i ∈ Finset.range (e/2+1), ∑ j ∈ Finset.range e, summand p e 0 .split s i (j+1) :=
    Finset.sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)
  have hkey : ∑ i ∈ Finset.range (e/2), summand p e 0 .inert s (i+1) 0 ≤
      ∑ i ∈ Finset.range (e/2), (summand p e 0 .split s (i+1) 0 +
        ∑ j ∈ Finset.range e, summand p e 0 .split s i (j+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have h2 : 2*(i+1) ≤ e := by omega
    exact (key p e s i hp h2).trans (Nat.add_le_add_left (rest_ge p e s i (by omega)) _)
  rw [Finset.sum_add_distrib] at hkey
  have h0 := base p e s
  omega

theorem result : Paper60.CMScanSpec.Goal.SplitDominates :=
  fun p e s hp => splitDominates p e s hp.two_le

end Paper60.CMScanWork.SplitDominates
