import SectionEightThreePacked

/-! # Evaluate the weight-one Eisenstein series by summing over multiples

At precision K+1 each divisor d contributes at d, 2d, ..., ⌊K/d⌋d.
The inner sum is independent of the Eisenstein index. This avoids
enumerating all divisors separately for each Fourier coefficient.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Five
open Mixed Three.Packed Finset

variable {N : ℕ} [NeZero N]

def multiples (R : ℤ) (K d : ℕ) : ℤ :=
  ∑ j ∈ range (K / d), R ^ ((j+1)*d)

def series (R : ℤ) (K : ℕ) (i : ZMod N) : ℤ :=
  beta i + 2 * (N : ℤ) * ∑ d ∈ range (K+1), delta i d * multiples R K d

private theorem multiples_eq (R : ℤ) (K d : ℕ) :
    multiples R K d = ∑ n ∈ range (K+1), if d ∈ n.divisors then R^n else 0 := by
  rw [← sum_filter]
  by_cases hd : d = 0
  · subst d
    simp [multiples, Nat.mem_divisors]
  have hp := Nat.pos_of_ne_zero hd
  refine sum_bij (fun j _ => (j+1)*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have le := (Nat.le_div_iff_mul_le hp).mp (mem_range.mp hj)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, Nat.mul_ne_zero (Nat.succ_ne_zero _) hd⟩⟩
  · intro a _ b _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp he)
  · intro n hn
    obtain ⟨hn, hm⟩ := mem_filter.mp hn
    obtain ⟨⟨k, rfl⟩, h⟩ := Nat.mem_divisors.mp hm
    cases k with
    | zero => simp at h
    | succ k =>
      rw [mul_comm] at hn
      exact ⟨k, mem_range.mpr ((Nat.le_div_iff_mul_le hp).mpr
        (Nat.le_of_lt_succ (mem_range.mp hn))), mul_comm _ _⟩

omit [NeZero N] in
theorem series_eq (R : ℤ) (K : ℕ) (i : ZMod N) :
    series R K i = pack R (K+1) (fourier i) := by
  unfold series pack
  simp_rw [multiples_eq, mul_sum]
  rw [sum_comm]
  have row (n : ℕ) (hn : n ∈ range (K+1)) :
      (∑ d ∈ range (K+1), 2 * (N : ℤ) * (delta i d *
        (if d ∈ n.divisors then R^n else 0))) =
      (2 * (N : ℤ) * ∑ d ∈ n.divisors, delta i d) * R^n := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    have he : (range (K+1)).filter (· ∈ n.divisors) = n.divisors := by
      ext d
      rw [mem_filter, and_iff_right_iff_imp]
      intro h
      exact mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2) (Nat.dvd_of_mem_divisors h))
        (mem_range.mp hn))
    rw [he, mul_sum, sum_mul]
    simp only [mul_assoc]
  rw [sum_congr rfl row, sum_range_succ', sum_range_succ' (fun n => fourier i n * R^n)]
  simp [fourier, add_comm]

theorem digits_le {K D : ℕ} (h : 2 * N * (K+1) ≤ D) (i : ZMod N) (n : Fin (K+1)) :
    |fourier i n| ≤ D := by
  have hn : n.val ≤ K+1 := n.isLt.le
  unfold fourier
  split
  · have hb : N ≤ D := by rw [Nat.mul_succ] at h; omega
    have hi := i.val_lt
    rw [abs_le]
    unfold beta
    split <;> omega
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℤ))]
  have hs : |∑ d ∈ n.val.divisors, delta i d| ≤ (K+1 : ℕ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ n.val.divisors, (1 : ℤ) := by
        apply sum_le_sum
        intro d _
        unfold delta
        split <;> split <;> decide
      _ ≤ _ := by
        simpa using (show (n.val.divisors.card : ℤ) ≤ ((K+1 : ℕ) : ℤ) by
          exact_mod_cast (Nat.card_divisors_le_self n.val).trans hn)
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by exact_mod_cast h)

theorem digits {K : ℕ} (h : 2 * N * (K+1) ≤ 65536) (i : ZMod N) (n : Fin (K+1)) :
    |fourier i n| ≤ 65536 :=
  digits_le (D := 65536) h i n

#print axioms digits_le
#print axioms series_eq
#print axioms digits

end Paper60.OggPort.Scan.Five
