import Mathlib

/-! # The numerical core of the upper bound at level 108

Let a group of order `n = 108 k` (`2 ≤ k ≤ 7`) act on a curve of genus `10` with quotient genus
`γ` and branch indices `e_P` (`P ∈ s`), so that `n (2γ - 2 + ∑ (1 - 1/e_P)) = 18`. If one branch
index is divisible by `6`, then `n = 216`. -/

namespace Paper60.Exceptional108

/-- Three branch indices `6j, x, y` with `1/(6j) + 1/x + 1/y = 1 - 1/(6k)`: only `k = 2`. -/
theorem triangle_k_eq_two (k j x y : ℕ) (hk : 2 ≤ k) (hk7 : k ≤ 7) (hj : 1 ≤ j) (hx : 2 ≤ x)
    (hy : 2 ≤ y)
    (h : (1 : ℚ) / (6 * j) + 1 / x + 1 / y = 1 - 1 / (6 * k)) : k = 2 := by
  have hxq : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hyq : (2 : ℚ) ≤ y := by exact_mod_cast hy
  have hjq : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have h1x : (1 : ℚ) / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hxq
  have h1y : (1 : ℚ) / y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hyq
  have h1j : (1 : ℚ) / (6 * j) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1k : (1 : ℚ) / (6 * k) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hx4 : x ≤ 4 := by
    by_contra hc
    have : (5 : ℚ) ≤ x := by exact_mod_cast (by omega : 5 ≤ x)
    have : (1 : ℚ) / x ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hy4 : y ≤ 4 := by
    by_contra hc
    have : (5 : ℚ) ≤ y := by exact_mod_cast (by omega : 5 ≤ y)
    have : (1 : ℚ) / y ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hj0 : (j : ℚ) ≠ 0 := by positivity
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hx0 : (x : ℚ) ≠ 0 := by positivity
  have hy0 : (y : ℚ) ≠ 0 := by positivity
  have hnat : k * (x * y + 6 * j * y + 6 * j * x) + j * x * y = 6 * j * k * x * y := by
    have h' := h
    field_simp at h'
    have : ((k * (x * y + 6 * j * y + 6 * j * x) + j * x * y : ℕ) : ℚ) =
        ((6 * j * k * x * y : ℕ) : ℚ) := by
      push_cast
      linear_combination h'
    exact_mod_cast this
  interval_cases x <;> interval_cases y <;> interval_cases k <;> omega

#print axioms triangle_k_eq_two

/-- The branch data of a group of order `n`, `216 ≤ n ≤ 756`, `108 ∣ n`, on a genus-ten curve,
with one branch index divisible by `6`, forces `n = 216`. -/
theorem branch_data_forces {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → ℕ) (P0 : ι)
    (h0 : P0 ∈ s) (h6 : 6 ∣ e P0) (h2 : ∀ P ∈ s, 2 ≤ e P) (γ n : ℕ) (hn : 216 ≤ n)
    (hn' : n ≤ 756) (hdvd : 108 ∣ n)
    (h : (n : ℚ) * (2 * γ - 2 + ∑ P ∈ s, (1 - 1 / (e P : ℚ))) = 18) : n = 216 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 2 ≤ k := by omega
  have hk7 : k ≤ 7 := by omega
  obtain ⟨j, hj⟩ := h6
  have hj1 : 1 ≤ j := by
    have := h2 P0 h0
    rw [hj] at this
    omega
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hjq : (1 : ℚ) ≤ j := by exact_mod_cast hj1
  have he0 : (e P0 : ℚ) = 6 * j := by rw [hj]; push_cast; ring
  have hterm (P : ι) (hP : P ∈ s) : (1 : ℚ) / 2 ≤ 1 - 1 / (e P : ℚ) ∧ 1 - 1 / (e P : ℚ) ≤ 1 := by
    have : (2 : ℚ) ≤ e P := by exact_mod_cast h2 P hP
    have h1 : (1 : ℚ) / e P ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    have h0' : (0 : ℚ) ≤ 1 / e P := by positivity
    constructor <;> linarith
  rw [← Finset.add_sum_erase s _ h0] at h
  set s' := s.erase P0 with hs'
  set T := ∑ P ∈ s', (1 - 1 / (e P : ℚ)) with hT
  have hTlow : (s'.card : ℚ) / 2 ≤ T := by
    have := Finset.card_nsmul_le_sum s' (fun P ↦ 1 - 1 / (e P : ℚ)) (1 / 2)
      (fun P hP ↦ (hterm P (Finset.mem_of_mem_erase hP)).1)
    rw [nsmul_eq_mul] at this
    linarith
  have hTup : T ≤ s'.card := by
    have := Finset.sum_le_card_nsmul s' (fun P ↦ 1 - 1 / (e P : ℚ)) 1
      (fun P hP ↦ (hterm P (Finset.mem_of_mem_erase hP)).2)
    rw [nsmul_eq_mul, mul_one] at this
    exact this
  have hT0 : 0 ≤ T := le_trans (by positivity) hTlow
  have h1j : (1 : ℚ) / (6 * j) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1j0 : (0 : ℚ) < 1 / (6 * j) := by positivity
  have hnq : (216 : ℚ) ≤ ((108 * k : ℕ) : ℚ) := by exact_mod_cast hn
  rw [he0] at h
  -- the quotient has genus zero
  have hγ : γ = 0 := by
    by_contra hc
    have : (1 : ℚ) ≤ γ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    have hpos : (5 : ℚ) / 6 ≤ 2 * γ - 2 + (1 - 1 / (6 * j) + T) := by linarith
    nlinarith
  subst hγ
  have hn0 : ((108 * k : ℕ) : ℚ) ≠ 0 := by positivity
  have hT' : T = 1 + 18 / ((108 * k : ℕ) : ℚ) + 1 / (6 * j) := by
    have hlin : 2 * ((0 : ℕ) : ℚ) - 2 + (1 - 1 / (6 * (j : ℚ)) + T) =
        18 / ((108 * k : ℕ) : ℚ) := by
      rw [eq_div_iff hn0, mul_comm]
      exact h
    simp only [Nat.cast_zero, mul_zero] at hlin
    linarith
  have h18 : 18 / ((108 * k : ℕ) : ℚ) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h18' : 0 < 18 / ((108 * k : ℕ) : ℚ) := by positivity
  have hcard : s'.card = 2 := by
    have hlo : (1 : ℚ) < s'.card := by linarith
    have hhi : (s'.card : ℚ) < 3 := by linarith
    have : 1 < s'.card := by exact_mod_cast hlo
    have : s'.card < 3 := by exact_mod_cast hhi
    omega
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hcard
  have hxs : x ∈ s := Finset.mem_of_mem_erase (hxy' ▸ Finset.mem_insert_self x {y})
  have hys : y ∈ s := Finset.mem_of_mem_erase (hxy' ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self y))
  rw [hT, hxy', Finset.sum_pair hxy] at hT'
  have hkey : (1 : ℚ) / (6 * j) + 1 / (e x) + 1 / (e y) = 1 - 1 / (6 * k) := by
    have : (18 : ℚ) / ((108 * k : ℕ) : ℚ) = 1 / (6 * k) := by
      push_cast
      field_simp
      ring
    rw [this] at hT'
    linarith
  have := triangle_k_eq_two k j (e x) (e y) hk hk7 hj1 (h2 x hxs) (h2 y hys) hkey
  subst this
  rfl

#print axioms branch_data_forces

end Paper60.Exceptional108
