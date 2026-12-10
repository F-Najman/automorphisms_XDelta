import Paper60.FullScanWork.LocalPositive

/-! # LocalBound69: the exact local count is bounded by the paper's `L_p`

`LW_le_localSum`: for a prime `p`, every splitting type `t`, valuation `δ` and cutoff `s`,
`localWeighted` (the inclusion–exclusion count `∑ e_p(f_p)(e-δ-n_p(f_p)+1)`) is at most
`localSum p e δ t s` (the paper's `L_p(e,δ,τ,s)` with `ρ(p^i) a(p^j)`), as used in the uniform
bound of Section 6.2.

Proof: Abel summation (`LocalPositive.abel1`) gives `LW = ∑_f r(f) · Δw(f)` with `Δw ≤ w`
(`w` nonnegative and decreasing), and `∑_f r(f) w(f) = L_p` after writing `f = p^i g`
with `g` primitive (`sym_sum` for split primes, pairing `x = 2i, 2i+1` for ramified ones). -/

namespace Paper60.FullScanWork.LocalBound69

open Paper60.CMScanSpec Paper60.FullScanSpec Finset
open Paper60.FullScanWork.LocalPositive

theorem wt_nonneg (e δ m : ℕ) : 0 ≤ wt e δ m := by unfold wt; split_ifs <;> positivity

theorem sum_range_extend {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → f x = 0) : ∑ x ∈ range a, f x = ∑ x ∈ range b, f x := by
  refine Finset.sum_subset (range_subset_range.mpr hab) fun x hx hx' => ?_
  rw [mem_range] at hx hx'
  exact h x (by omega) hx

/-! ### Abel summation: `LW ≤ ∑ r · w` -/

theorem LW_inert_le (p e δ s : ℕ) :
    LW p e δ s .inert ≤ ∑ x ∈ range (e+1), Fv p .inert s x 0 * wt e δ (2*x) := by
  unfold LW
  simp only [LW_term]
  simp only [reduceCtorEq, ite_false, sum_range_one, norms, exact_inert]
  rw [abel1 (fun x => wt e δ (2*x)) _ _ (wt_zero _ _ _ (by omega))]
  refine sum_le_sum fun x _ => ?_
  have h1 := Fv_nonneg p .inert s x 0
  have h2 := wt_nonneg e δ (2*(x+1))
  nlinarith

theorem LW_ram_le (p e δ s : ℕ) :
    LW p e δ s .ram ≤ ∑ x ∈ range (e+1), Fv p .ram s x 0 * wt e δ x := by
  unfold LW
  simp only [LW_term]
  simp only [reduceCtorEq, ite_false, sum_range_one, norms, exact_ram]
  rw [abel1 (fun x => wt e δ x) _ _ (wt_zero _ _ _ (by omega))]
  refine sum_le_sum fun x _ => ?_
  have h1 := Fv_nonneg p .ram s x 0
  have h2 := wt_nonneg e δ (x+1)
  nlinarith

theorem LW_split_le (p e δ s : ℕ) :
    LW p e δ s .split ≤ ∑ x ∈ range (e+1), ∑ y ∈ range (e+1),
      Fv p .split s x y * wt e δ (x+y) := by
  unfold LW
  simp only [LW_term]
  simp only [ite_true, norms, exact_split]
  have h1 : ∀ x, ∑ y ∈ range (e+1), wt e δ (x+y) *
      D1 (fun j => D1 (fun i => Fv p .split s i j) x) y =
      ∑ y ∈ range (e+1), D1 (fun i => Fv p .split s i y) x *
        (wt e δ (x+y) - wt e δ (x+y+1)) := by
    intro x
    rw [abel1 (fun y => wt e δ (x+y)) _ _ (wt_zero _ _ _ (by omega))]
    rfl
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ y, ∑ x ∈ range (e+1), D1 (fun i => Fv p .split s i y) x *
      (wt e δ (x+y) - wt e δ (x+y+1)) =
      ∑ x ∈ range (e+1), Fv p .split s x y *
        ((wt e δ (x+y) - wt e δ (x+y+1)) - (wt e δ (x+1+y) - wt e δ (x+1+y+1))) := by
    intro y
    simp only [mul_comm (D1 _ _)]
    rw [abel1 (fun x => wt e δ (x+y) - wt e δ (x+y+1)) _ _
      (by rw [wt_zero _ _ _ (by omega), wt_zero _ _ _ (by omega)]; simp)]
  simp only [h2]
  rw [sum_comm]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hF := Fv_nonneg p .split s x y
  have ha := wt_anti e δ (x+y+1)
  have hb := wt_nonneg e δ (x+y+2)
  simp only [show x+1+y = x+y+1 by ring, show x+y+1+1 = x+y+2 by ring]
  nlinarith

/-! ### Reindexing `∑ r · w` as `L_p` -/

/-- Multiplicity of primitive ideals of norm `p^j` at a split prime. -/
def m2 (j : ℕ) : ℤ := if j = 0 then 1 else 2

theorem sym_sum (K : ℕ → ℕ → ℤ) : ∀ N : ℕ,
    ∑ x ∈ range N, ∑ y ∈ range N, K (min x y) (max x y - min x y) =
      ∑ i ∈ range N, ∑ j ∈ range (N - i), m2 j * K i j
  | 0 => by simp
  | N+1 => by
    have ih := sym_sum K N
    rw [sum_range_succ, sum_range_succ (fun i => ∑ j ∈ range (N + 1 - i), m2 j * K i j)]
    simp only [sum_range_succ]
    have e1 : ∀ x ∈ range N, K (min x N) (max x N - min x N) = K x (N - x) := by
      intro x hx; rw [mem_range] at hx
      rw [min_eq_left hx.le, max_eq_right hx.le]
    have e2 : ∀ y ∈ range N, K (min N y) (max N y - min N y) = K y (N - y) := by
      intro y hy; rw [mem_range] at hy
      rw [min_eq_right hy.le, max_eq_left hy.le]
    have e3 : ∀ i ∈ range N, ∑ j ∈ range (N + 1 - i), m2 j * K i j =
        ∑ j ∈ range (N - i), m2 j * K i j + 2 * K i (N - i) := by
      intro i hi; rw [mem_range] at hi
      rw [show N + 1 - i = (N - i) + 1 by omega, sum_range_succ]
      simp [m2, show N - i ≠ 0 by omega]
    rw [sum_add_distrib, sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, sum_add_distrib, ih]
    simp only [min_self, max_self, Nat.sub_self, Nat.sub_self, show N + 1 - N = 1 by omega,
      sum_range_one, m2, ite_true, one_mul, ← mul_sum]
    ring

theorem rho_split {p : ℕ} (hp : p.Prime) (i : ℕ) : rho p i .split = Nat.totient (p ^ i) := by
  rcases i with _ | k
  · simp [rho]
  · rw [Nat.totient_prime_pow_succ hp]; rfl

theorem rho_ram (p i : ℕ) : rho p i .ram = p ^ i := by
  rcases i with _ | k <;> simp [rho]

theorem term_eq (r m e δ i j s : ℕ) :
    ((if δ+2*i+j ≤ e ∧ s ≤ i+j then r * m * (e-δ-2*i-j+1) else 0 : ℕ) : ℤ) =
      (if s ≤ i+j then (r:ℤ) else 0) * m * wt e δ (2*i+j) := by
  unfold wt
  rw [show e-δ-2*i-j = e-δ-(2*i+j) by omega]
  by_cases h1 : δ + (2*i+j) ≤ e
  · have h1' : δ+2*i+j ≤ e := by omega
    by_cases h2 : s ≤ i+j <;> simp [h1, h1', h2]
  · have h1' : ¬ δ+2*i+j ≤ e := by omega
    simp [h1, h1']

theorem localSum_eq' (p e δ s : ℕ) (t : Splitting) :
    (localSum p e δ t s : ℤ) = ∑ i ∈ range (e/2+1), ∑ j ∈ range (e+1),
      (if s ≤ i+j then (rho p i t : ℤ) else 0) * (CMScanSpec.multiplicity j t : ℤ) *
        wt e δ (2*i+j) := by
  unfold localSum
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  exact sum_congr rfl fun j _ => term_eq _ _ _ _ _ _ _

theorem localSum_inert (p e δ s : ℕ) :
    (localSum p e δ .inert s : ℤ) = ∑ x ∈ range (e+1), Fv p .inert s x 0 * wt e δ (2*x) := by
  rw [localSum_eq']
  have hj : ∀ i, ∑ j ∈ range (e+1), (if s ≤ i+j then (rho p i .inert : ℤ) else 0) *
      (CMScanSpec.multiplicity j .inert : ℤ) * wt e δ (2*i+j) =
      Fv p .inert s i 0 * wt e δ (2*i) := by
    intro i
    rw [sum_eq_single 0]
    · simp only [Fv, norms, ratio, CMScanSpec.multiplicity, add_zero, Nat.cast_one, mul_one]
      rfl
    · intro j _ hj0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      simp [CMScanSpec.multiplicity]
    · intro h; simp at h
  simp only [hj]
  refine (sum_range_extend (by omega) fun x hx hx' => ?_)
  rw [wt_zero _ _ _ (by omega), mul_zero]

theorem sum_pairs (K : ℕ → ℤ) : ∀ M : ℕ,
    ∑ x ∈ range (2*M), K x = ∑ i ∈ range M, (K (2*i) + K (2*i+1))
  | 0 => by simp
  | M+1 => by
    rw [show 2*(M+1) = 2*M+1+1 by ring, sum_range_succ, sum_range_succ, sum_pairs K M,
      sum_range_succ]
    ring

theorem localSum_ram (p e δ s : ℕ) :
    (localSum p e δ .ram s : ℤ) = ∑ x ∈ range (e+1), Fv p .ram s x 0 * wt e δ x := by
  rw [localSum_eq']
  have hj : ∀ i, ∑ j ∈ range (e+1), (if s ≤ i+j then (rho p i .ram : ℤ) else 0) *
      (CMScanSpec.multiplicity j .ram : ℤ) * wt e δ (2*i+j) =
      Fv p .ram s (2*i) 0 * wt e δ (2*i) + Fv p .ram s (2*i+1) 0 * wt e δ (2*i+1) := by
    intro i
    rw [sum_range_extend (b := e+2) (by omega) (fun j hj hj' => by
      rw [wt_zero _ _ _ (by omega), mul_zero])]
    rw [← sum_range_extend (a := 2) (b := e+2) (by omega) (fun j hj hj' => by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      simp [CMScanSpec.multiplicity])]
    have h1 : (2*i+1)/2 = i := by omega
    have h2 : (2*i)/2 = i := by omega
    have h3 : (2*i+1+1)/2 = i+1 := by omega
    simp [sum_range_succ, Fv, norms, ratio, CMScanSpec.multiplicity, rho_ram, h1, h2, h3]
  simp only [hj]
  rw [← sum_pairs (fun x => Fv p .ram s x 0 * wt e δ x)]
  exact (sum_range_extend (by omega) fun x hx hx' => by
    rw [wt_zero _ _ _ (by omega), mul_zero]).symm

theorem mult_split (j : ℕ) : (CMScanSpec.multiplicity j .split : ℤ) = m2 j := by
  rcases j with _ | j <;> simp [CMScanSpec.multiplicity, m2]

theorem localSum_split {p : ℕ} (hp : p.Prime) (e δ s : ℕ) :
    (localSum p e δ .split s : ℤ) = ∑ x ∈ range (e+1), ∑ y ∈ range (e+1),
      Fv p .split s x y * wt e δ (x+y) := by
  rw [localSum_eq']
  set K : ℕ → ℕ → ℤ := fun i j =>
    (if s ≤ i+j then (Nat.totient (p^i) : ℤ) else 0) * wt e δ (2*i+j) with hK
  have hxy : ∀ x y, Fv p .split s x y * wt e δ (x+y) = K (min x y) (max x y - min x y) := by
    intro x y
    have e1 : min x y + (max x y - min x y) = max x y := by omega
    have e2 : 2 * min x y + (max x y - min x y) = x + y := by omega
    simp only [hK, Fv, norms, ratio, e1, e2]
    rfl
  simp only [hxy]
  rw [sym_sum K (e+1)]
  rw [sum_range_extend (a := e/2+1) (b := e+1) (by omega) (fun i hi hi' => by
    refine sum_eq_zero fun j _ => ?_
    rw [wt_zero _ _ _ (by omega), mul_zero])]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_range_extend (a := e+1-i) (b := e+1) (by omega) (fun j hj hj' => by
    simp only [hK]; rw [wt_zero _ _ _ (by omega)]; simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [mult_split, rho_split hp]
  simp only [hK]
  ring

/-- **`E_p ≤ L_p`** for every splitting type, valuation and cutoff. -/
theorem LW_le_localSum {p : ℕ} (hp : p.Prime) (e δ s : ℕ) (t : Splitting) :
    LW p e δ s t ≤ (localSum p e δ t s : ℤ) := by
  cases t with
  | split => rw [localSum_split hp]; exact LW_split_le p e δ s
  | inert => rw [localSum_inert]; exact LW_inert_le p e δ s
  | ram => rw [localSum_ram]; exact LW_ram_le p e δ s

theorem lw_le_localSum {p : ℕ} (hp : p.Prime) (e D c : ℕ) :
    localWeighted p e D c false ≤
      (localSum p e (D.factorization p) (splitAt p D) (conductorCutoff p D c) : ℤ) := by
  rw [localWeighted_eq]; exact LW_le_localSum hp _ _ _ _

end Paper60.FullScanWork.LocalBound69
