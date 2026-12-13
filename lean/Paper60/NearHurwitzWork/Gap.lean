import Paper60.AutomorphismLiftingWork.HurwitzGap
import Paper60.AutomorphismLiftingWork.PlaceStab

/-! # Branch data of large automorphism groups: the near-Hurwitz signatures

Let a finite group of order `n` act on a curve of genus `g ≥ 2`, with quotient of genus `γ` and
branch multiset `e` (all `eᵢ ≥ 2`, `eᵢ ∣ n`), so that Riemann–Hurwitz reads
`n (2γ - 2 + ∑ (1 - 1/eᵢ)) = K`, `K = 2g - 2`.

* `three_of_branch`: if `0 < K` and `6 K < n` (i.e. `n > 12 (g - 1)`), then `γ = 0` and `e` has
  exactly three elements `a, b, c`, with `n/a + n/b + n/c + K = n`.  (Generic in `n` and `K`.)
* `mem_of_branch`: the same, combined with a finite check over the divisors of `n`: if every
  solution `(a, b, c)` of `n/a + n/b + n/c + K = n` in divisors `≥ 2` of `n` has entries in a list
  `S`, then every branch index lies in `S`.  With `S = []` this excludes the order `n`.

The finite checks are instantiated in `GapChecks`.  For example, with `K = 2g - 2`,
`n = 48 (g - 1)` forces `e = {2, 3, 8}` (`n = 1152, K = 48`; `n = 1920, K = 80`;
`n = 768, K = 32`), `n = 30 (g - 1)` forces `e = {2, 3, 10}` (`n = 480, K = 32`),
`n = (96/5) (g - 1)` forces `e = {2, 3, 16}` (`n = 768, K = 80`), and `n = 512, 720, 1152, 1536`
with the corresponding `K` admit no branch data at all.  Note that this is stronger than the
Hurwitz gap: deficits `2/45 ∈ (1/24, 1/20)` (`n = 720, K = 32`) are excluded as well.
-/

namespace Paper60.NearHurwitzWork

/-- Clearing denominators in branch data. -/
theorem mul_sum_branch_eq (N : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ N) :
    (N : ℚ) * (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      N * (Multiset.card e : ℚ) - ((e.map fun n : ℕ ↦ N / n).sum : ℕ) := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons a e ih =>
    have ha := he a (Multiset.mem_cons_self a e)
    have ih' := ih fun n hn ↦ he n (Multiset.mem_cons_of_mem hn)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have ha0 : (a : ℚ) ≠ 0 := by have := ha.1; positivity
    rw [Nat.cast_div ha.2 ha0]
    rw [mul_add, ih']
    field_simp
    push_cast
    ring

theorem nat_branch_eq (N K γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ N)
    (h : (N : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = K) :
    2 * N * γ + N * Multiset.card e = 2 * N + K + (e.map fun n : ℕ ↦ N / n).sum := by
  have hs := mul_sum_branch_eq N e he
  have h' : (2 * N * γ + N * Multiset.card e : ℚ) =
      2 * N + K + ((e.map fun n : ℕ ↦ N / n).sum : ℕ) := by
    linear_combination h - hs
  exact_mod_cast h'

theorem sum_div_le (N : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n) :
    (e.map fun n : ℕ ↦ N / n).sum ≤ Multiset.card e * (N / 2) := by
  have := Multiset.sum_le_card_nsmul (e.map fun n : ℕ ↦ N / n) (N / 2) fun q hq ↦ by
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hq
    exact Nat.div_le_div_left (he n hn) (by norm_num)
  simpa [smul_eq_mul] using this

theorem div_cases (N : ℕ) {x : ℕ} (h2 : 2 ≤ x) : N / x = N / 2 ∨ N / x ≤ N / 3 := by
  rcases Nat.lt_or_ge x 3 with h | h
  · left
    have : x = 2 := by omega
    rw [this]
  · right
    exact Nat.div_le_div_left h (by norm_num)

/-- **Generic shape of the branch data of a large group**: for `0 < K` and `6 K < n`, the
quotient has genus `0` and exactly three branch points. -/
theorem three_of_branch {n K γ : ℕ} {e : Multiset ℕ} (he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ n)
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (h : (n : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum) = K) :
    γ = 0 ∧ ∃ a b c : ℕ, e = {a, b, c} ∧ n / a + n / b + n / c + K = n := by
  have hnat := nat_branch_eq n K γ e he h
  have hle := sum_div_le n e fun x hx ↦ (he x hx).1
  obtain ⟨m, rfl⟩ := hn
  have hm2 : 2 * m / 2 = m := by omega
  rw [hm2] at hle
  generalize hS : (e.map fun x : ℕ ↦ 2 * m / x).sum = S at hnat hle
  generalize hr : Multiset.card e = r at hnat hle
  -- `γ = 0`
  have hγ : γ = 0 := by
    rcases Nat.eq_zero_or_pos γ with h0 | hpos
    · exact h0
    exfalso
    have h1 : m * γ ≥ m := Nat.le_mul_of_pos_right _ hpos
    have e1 : 2 * (2 * m) * γ = 4 * (m * γ) := by ring
    have e2 : 2 * m * r = 2 * (m * r) := by ring
    have e3 : r * m = m * r := by ring
    rw [e1, e2] at hnat
    rw [e3] at hle
    -- `m r ≤ K`, so `r = 0`, then `4 m γ = 4 m + K`
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      simp only [mul_zero] at hnat hle
      rcases Nat.lt_or_ge γ 2 with hγ2 | hγ2
      · have : γ = 1 := by omega
        subst this
        omega
      · have h2 : m * γ ≥ m * 2 := Nat.mul_le_mul_left _ hγ2
        omega
    · have h2 : m * r ≥ m := Nat.le_mul_of_pos_right _ hrpos
      omega
  subst hγ
  simp only [mul_zero, zero_add] at hnat
  have e2 : 2 * m * r = 2 * (m * r) := by ring
  have e3 : r * m = m * r := by ring
  rw [e2] at hnat
  rw [e3] at hle
  have hr34 : r = 3 ∨ r = 4 := by
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · exfalso
      have : m * r ≤ m * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases Nat.lt_or_ge r 5 with h5 | h5
    · omega
    · exfalso
      have : m * r ≥ m * 5 := Nat.mul_le_mul_left _ h5
      omega
  refine ⟨rfl, ?_⟩
  subst hS
  subst hr
  obtain ⟨l, rfl⟩ := Quot.exists_rep e
  have he' : ∀ x ∈ l, 2 ≤ x ∧ x ∣ 2 * m := fun x hx ↦ he x hx
  change 2 * (m * l.length) = 2 * (2 * m) + K + (l.map fun x : ℕ ↦ 2 * m / x).sum at hnat
  change l.length = 3 ∨ l.length = 4 at hr34
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, l⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hr34 <;> try omega
  · refine ⟨a, b, c, rfl, ?_⟩
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    omega
  · exfalso
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    have hd := he' d (by simp)
    have := div_cases (2 * m) ha.1
    have := div_cases (2 * m) hb.1
    have := div_cases (2 * m) hc.1
    have := div_cases (2 * m) hd.1
    omega

/-- **Branch indices from a finite check.**  `D` contains every divisor `≥ 2` of `n`, and every
solution of `n/a + n/b + n/c + K = n` in `D` has entries in `S`. -/
theorem mem_of_branch {n K γ : ℕ} {e : Multiset ℕ} (S D : List ℕ)
    (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n →
      a ∈ S ∧ b ∈ S ∧ c ∈ S)
    (he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ n) (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (h : (n : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum) = K) :
    γ = 0 ∧ e ≠ 0 ∧ ∀ x ∈ e, x ∈ S := by
  obtain ⟨hγ, a, b, c, rfl, hsum⟩ := three_of_branch he hn hK0 hK h
  have ha := he a (by simp)
  have hb := he b (by simp)
  have hc := he c (by simp)
  have key := htri a (hD a ha.1 ha.2) b (hD b hb.1 hb.2) c (hD c hc.1 hc.2) hsum
  refine ⟨hγ, by simp, fun x hx ↦ ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact key.1
  · exact key.2.1
  · exact key.2.2

end Paper60.NearHurwitzWork
