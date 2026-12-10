import Paper60.CMScanTargets
import Paper60.CMScanWork.SplitDominates
import Paper60.CMScanWork.LocalMonotone

/-! # OddKappa  (odd-prime half of Lemma 6.6)

For an odd prime `q` and `e ≥ 1`,
`κ(q,e) ≤ ((e+1)^2 + 2e)/(1 - 1/q) · q^(-e/2)`.

Proof (following the manuscript):
* drop the cutoffs (`LocalMonotone`);
* the inert sum is dominated by the split sum (`SplitDominates`);
* split sum `≤ (e+1)^2 · ∑_{i ≤ ⌊e/2⌋} q^i` since `ρ(q^i) ≤ q^i` and for fixed `i` the
  `j`-sum equals `(e-2i+1)^2`;
* ramified sum `≤ 2e · ∑_{i < ⌊(e+1)/2⌋} q^i` (only `j ∈ {0,1}` contribute);
* geometric series: `(q-1) ∑_{i<n} q^i ≤ q^n`, and `√q^{2i+1} ≤ √q^e`, `q^i ≤ √q^e`;
* `ψ(q^e) ≥ q^e`. -/

namespace Paper60.CMScanWork.OddKappa

open Paper60.CMScanSpec Finset

/-! ## Natural-number bounds on the local sums -/

/-- The split `j`-sum for a fixed row: `∑_{j ≤ n} m(j) (n-j+1) = (n+1)^2`. -/
theorem split_inner_exact (n : ℕ) :
    ∑ j ∈ range (n+1), multiplicity j .split * (n-j+1) = (n+1)^2 := by
  induction n with
  | zero => simp [Paper60.CMScanSpec.multiplicity]
  | succ n ih =>
    rw [sum_range_succ]
    have hm : ∑ j ∈ range (n+1), multiplicity j .split = 2*n+1 := by
      rw [sum_range_succ']
      simp [Paper60.CMScanSpec.multiplicity]
      ring
    have hc : ∑ j ∈ range (n+1), multiplicity j .split * (n+1-j+1) =
        ∑ j ∈ range (n+1), (multiplicity j .split * (n-j+1) + multiplicity j .split) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      have : n+1-j+1 = (n-j+1) + 1 := by omega
      rw [this]; ring
    rw [hc, sum_add_distrib, ih, hm]
    simp [Paper60.CMScanSpec.multiplicity]
    ring

theorem split_inner (n E : ℕ) (hn : n ≤ E) :
    ∑ j ∈ range (E+1), (if j ≤ n then multiplicity j .split * (n-j+1) else 0) = (n+1)^2 := by
  rw [← split_inner_exact n]
  symm
  apply sum_subset_zero_on_sdiff
  · intro j hj; simp at hj ⊢; omega
  · intro j hj; simp at hj; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ j ≤ n))]
  · intro j hj; simp at hj; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : j ≤ n))]

theorem rho_split_le (p i : ℕ) : rho p i .split ≤ p^i := by
  cases i with
  | zero => simp [rho]
  | succ k => simp only [rho, pow_succ]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem rho_ram (p i : ℕ) : rho p i .ram = p^i := by
  cases i <;> simp [rho]

theorem split_bound (p e : ℕ) :
    localSum p e 0 .split 0 ≤ (e+1)^2 * ∑ i ∈ range (e/2+1), p^i := by
  unfold localSum
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have h2i : 2*i ≤ e := by omega
  calc ∑ j ∈ range (e+1), (if 0+2*i+j ≤ e ∧ 0 ≤ i+j then
          rho p i .split * multiplicity j .split * (e-0-2*i-j+1) else 0)
      ≤ ∑ j ∈ range (e+1), p^i *
          (if j ≤ e-2*i then multiplicity j .split * ((e-2*i)-j+1) else 0) := by
        apply sum_le_sum
        intro j _
        split_ifs with h1 h2 h2
        · have e1 : e-0-2*i-j+1 = (e-2*i)-j+1 := by omega
          rw [e1, mul_assoc]
          exact Nat.mul_le_mul_right _ (rho_split_le p i)
        · omega
        · exact Nat.zero_le _
        · exact Nat.zero_le _
    _ = p^i * (e-2*i+1)^2 := by rw [← mul_sum, split_inner _ _ (by omega)]
    _ ≤ (e+1)^2 * p^i := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)

theorem unram_bound (p e a : ℕ) (hp : 2 ≤ p) :
    unram p e a ≤ (e+1)^2 * ∑ i ∈ range (e/2+1), p^i := by
  refine (LocalMonotone.unram_le_zero p e a).trans ?_
  unfold unram
  rw [max_eq_left (SplitDominates.splitDominates p e 0 hp)]
  exact split_bound p e

theorem ram_row (p e i : ℕ) (he : 1 ≤ e) :
    ∑ j ∈ range (e+1), (if 1+2*i+j ≤ e ∧ 0 ≤ i+j then
        rho p i .ram * multiplicity j .ram * (e-1-2*i-j+1) else 0) ≤
      2*e * (if 2*i+1 ≤ e then p^i else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k+1 := ⟨e-1, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have hz : ∀ j ∈ range k, (if 1+2*i+(j+1+1) ≤ k+1 ∧ 0 ≤ i+(j+1+1) then
      rho p i .ram * multiplicity (j+1+1) .ram * (k+1-1-2*i-(j+1+1)+1) else 0) = 0 := by
    intro j _
    simp [Paper60.CMScanSpec.multiplicity]
  rw [sum_eq_zero hz, rho_ram]
  simp only [Paper60.CMScanSpec.multiplicity, zero_add, mul_one]
  have a1 : k+1-1-2*i-1+1 ≤ k+1 := by omega
  have a2 : k+1-1-2*i-0+1 ≤ k+1 := by omega
  have b1 := Nat.mul_le_mul_left (p^i) a1
  have b2 := Nat.mul_le_mul_left (p^i) a2
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | omega | linarith [Nat.zero_le (p^i*(k+1))]

/-- Ramified bound: `L_q(e,1,ram,c) ≤ 2e ∑_{i < ⌊(e+1)/2⌋} q^i`. -/
theorem ram_bound (p e c : ℕ) (he : 1 ≤ e) :
    localSum p e 1 .ram c ≤ 2*e * ∑ i ∈ range ((e+1)/2), p^i := by
  refine (LocalMonotone.localSum_le_zero p e 1 .ram c).trans ?_
  unfold localSum
  calc _ ≤ ∑ i ∈ range (e/2+1), 2*e*(if 2*i+1 ≤ e then p^i else 0) :=
        sum_le_sum fun i _ => ram_row p e i he
    _ = 2*e * ∑ i ∈ range (e/2+1), (if 2*i+1 ≤ e then p^i else 0) := by rw [mul_sum]
    _ = _ := by
      congr 1
      rw [← sum_filter]
      congr 1
      ext i; simp only [mem_filter, mem_range]; omega

/-! ## Real-number estimates -/

/-- Geometric series: `(∑_{i<n} q^i)(q-1) ≤ q^n`. -/
theorem geom_le (q : ℝ) (n : ℕ) : (∑ i ∈ range n, q^i) * (q-1) ≤ q^n := by
  rw [geom_sum_mul]; linarith

theorem foldr_max_le (l : List ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x ∈ l, x ≤ C) :
    l.foldr max 0 ≤ C := by
  induction l with
  | nil => simpa using hC
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Every odd type contributes at most `((e+1)^2+2e) q √q^e / (q-1)`. -/
theorem oddTerm_le (q e a : ℕ) (quad : Bool) (hq : 3 ≤ q) (he : 1 ≤ e) :
    oddTerm q e a quad ≤
      (((e:ℝ)+1)^2+2*e) * q * (Real.sqrt q)^e / ((q:ℝ)-1) := by
  have hs2 : (Real.sqrt q)^2 = (q:ℝ) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ q))
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0:ℝ) < q - 1 := by linarith
  have hU : (unram q e a : ℝ) ≤ ((e:ℝ)+1)^2 * ∑ i ∈ range (e/2+1), (q:ℝ)^i := by
    exact_mod_cast unram_bound q e a (by omega)
  have hR : (localSum q e 1 .ram (if quad then 0 else max a 1) : ℝ) ≤
      2*e * ∑ i ∈ range ((e+1)/2), (q:ℝ)^i := by
    exact_mod_cast ram_bound q e _ he
  have hA : (∑ i ∈ range (e/2+1), (q:ℝ)^i) * (q-1) ≤ q * (Real.sqrt q)^e := by
    refine (geom_le _ _).trans ?_
    calc (q:ℝ)^(e/2+1) = q * ((Real.sqrt q)^2)^(e/2) := by rw [hs2]; ring
      _ = q * (Real.sqrt q)^(2*(e/2)) := by rw [pow_mul]
      _ ≤ q * (Real.sqrt q)^e := by
        gcongr
        omega
  obtain ⟨m, hm⟩ : ∃ m, (e+1)/2 = m+1 := ⟨(e+1)/2-1, by omega⟩
  have hme : 2*m+1 ≤ e := by omega
  have hB : Real.sqrt q * (∑ i ∈ range ((e+1)/2), (q:ℝ)^i) * (q-1) ≤ q * (Real.sqrt q)^e := by
    calc Real.sqrt q * (∑ i ∈ range ((e+1)/2), (q:ℝ)^i) * (q-1)
        = Real.sqrt q * ((∑ i ∈ range ((e+1)/2), (q:ℝ)^i) * (q-1)) := by ring
      _ ≤ Real.sqrt q * (q:ℝ)^((e+1)/2) := by gcongr; exact geom_le _ _
      _ = q * (Real.sqrt q)^(2*m+1) := by rw [hm, pow_succ, pow_succ, pow_mul, hs2]; ring
      _ ≤ q * (Real.sqrt q)^e := by
        gcongr
  unfold oddTerm
  rw [le_div_iff₀ hq1]
  calc ((unram q e a : ℝ) + Real.sqrt q *
        (localSum q e 1 .ram (if quad then 0 else max a 1) : ℝ)) * (q-1)
      ≤ (((e:ℝ)+1)^2 * ∑ i ∈ range (e/2+1), (q:ℝ)^i +
          Real.sqrt q * (2*e * ∑ i ∈ range ((e+1)/2), (q:ℝ)^i)) * (q-1) := by
        gcongr
    _ = ((e:ℝ)+1)^2 * ((∑ i ∈ range (e/2+1), (q:ℝ)^i) * (q-1)) +
          2*e * (Real.sqrt q * (∑ i ∈ range ((e+1)/2), (q:ℝ)^i) * (q-1)) := by ring
    _ ≤ ((e:ℝ)+1)^2 * (q * (Real.sqrt q)^e) + 2*e * (q * (Real.sqrt q)^e) := by
        gcongr
    _ = (((e:ℝ)+1)^2+2*e) * q * (Real.sqrt q)^e := by ring

/-- `Λ_q(e) ≤ ((e+1)^2+2e) q √q^e / (q-1)` for odd primes `q`. -/
theorem lam_le (q e : ℕ) (hq : 3 ≤ q) (hq2 : q ≠ 2) (he : 1 ≤ e) :
    lam q e ≤ (((e:ℝ)+1)^2+2*e) * q * (Real.sqrt q)^e / ((q:ℝ)-1) := by
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  unfold lam
  rw [ite_eq_right_of_eq_false _ _ (eq_false hq2)]
  apply foldr_max_le
  · apply div_nonneg
    · positivity
    · linarith
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact oddTerm_le q e t.1 t.2 hq he

theorem rpow_neg_half (q : ℝ) (hq : 0 ≤ q) (e : ℕ) :
    q^(-(e:ℝ)/2) = ((Real.sqrt q)^e)⁻¹ := by
  rw [neg_div, Real.rpow_neg hq, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hq]
  congr 2
  ring

theorem result : Paper60.CMScanSpec.Goal.OddKappa := by
  intro q e hq hq2 he
  have hq3n : 3 ≤ q := by have := hq.two_le; omega
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq3n
  have hq1 : (0:ℝ) < q - 1 := by linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt q * Real.sqrt q = (q:ℝ) := Real.mul_self_sqrt (by linarith)
  have hC := lam_le q e hq3n hq2 he
  have hCnn : 0 ≤ (((e:ℝ)+1)^2+2*e) * q * (Real.sqrt q)^e / ((q:ℝ)-1) := by
    apply div_nonneg
    · positivity
    · linarith
  have hqe : (0:ℝ) < (q:ℝ)^e := by positivity
  have hpsi : (q:ℝ)^e ≤ ((q^e + q^(e-1) : ℕ) : ℝ) := by
    push_cast
    have : (0:ℝ) ≤ (q:ℝ)^(e-1) := by positivity
    linarith
  unfold kappa
  rw [rpow_neg_half _ (by linarith)]
  calc lam q e / ((q^e + q^(e-1) : ℕ) : ℝ)
      ≤ ((((e:ℝ)+1)^2+2*e) * q * (Real.sqrt q)^e / ((q:ℝ)-1)) /
          ((q^e + q^(e-1) : ℕ) : ℝ) := by
        gcongr
    _ ≤ ((((e:ℝ)+1)^2+2*e) * q * (Real.sqrt q)^e / ((q:ℝ)-1)) / (q:ℝ)^e :=
        div_le_div_of_nonneg_left hCnn hqe hpsi
    _ = (((e:ℝ)+1)^2+2*e) / (1 - 1/(q:ℝ)) * ((Real.sqrt q)^e)⁻¹ := by
        have hqe' : (q:ℝ)^e = (Real.sqrt q)^e * (Real.sqrt q)^e := by
          rw [← mul_pow, hss]
        have hq0 : (q:ℝ) ≠ 0 := by positivity
        have hq1' : (q:ℝ) - 1 ≠ 0 := ne_of_gt hq1
        have h1q : 1 - 1/(q:ℝ) = ((q:ℝ)-1)/q := by field_simp
        have hse : (Real.sqrt q)^e ≠ 0 := by positivity
        rw [hqe', h1q]
        field_simp

end Paper60.CMScanWork.OddKappa
