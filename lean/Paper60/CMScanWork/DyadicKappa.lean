import Paper60.CMScanTargets
import Paper60.CMScanWork.SplitDominates
import Paper60.CMScanWork.LocalMonotone
import Paper60.CMScanWork.OddKappa

/-! # DyadicKappa  (two-adic half of Lemma 6.6)

For `e ≥ 1`, `κ(2,e) ≤ 2((e+1)^2+4e) 2^(-e/2)`.

Proof (following the manuscript, "in the same way" as the odd case):
* every dyadic candidate `twoTerm e u k` is a sum of an unramified part (`δ = 0`),
  twice a `δ = 2` ramified sum and `√8` times the larger of the two `δ = 3` twists;
* the unramified part is `≤ (e+1)^2 ∑_{i ≤ ⌊e/2⌋} 2^i ≤ 2 (e+1)^2 √2^e`
  (`OddKappa.unram_bound`, geometric series);
* for `δ ≥ 1` the ramified sum is `≤ 2e ∑_{i ≤ ⌊(e-δ)/2⌋} 2^i` (`ram_bound_gen`);
  hence the `δ = 2` part is `≤ 2 · 2e · √2^e` and the `δ = 3` part
  (both twists `±8`) is `≤ √8 · 2e · 2^{⌊(e-1)/2⌋} ≤ 4e √2^e`;
* `Λ_2(e) ≤ 2((e+1)^2+4e) √2^e` and `ψ(2^e) ≥ 2^e`. -/

namespace Paper60.CMScanWork.DyadicKappa

open Paper60.CMScanSpec Finset

/-- One row of a ramified local sum with `δ ≥ 1`. -/
theorem ram_row_gen (p e δ i : ℕ) (he : 1 ≤ e) (hδ : 1 ≤ δ) :
    ∑ j ∈ range (e+1), (if δ+2*i+j ≤ e ∧ 0 ≤ i+j then
        rho p i .ram * multiplicity j .ram * (e-δ-2*i-j+1) else 0) ≤
      2*e * (if δ+2*i ≤ e then p^i else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k+1 := ⟨e-1, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have hz : ∀ j ∈ range k, (if δ+2*i+(j+1+1) ≤ k+1 ∧ 0 ≤ i+(j+1+1) then
      rho p i .ram * multiplicity (j+1+1) .ram * (k+1-δ-2*i-(j+1+1)+1) else 0) = 0 := by
    intro j _
    simp [Paper60.CMScanSpec.multiplicity]
  rw [sum_eq_zero hz, OddKappa.rho_ram]
  simp only [Paper60.CMScanSpec.multiplicity, zero_add, mul_one]
  have a1 : k+1-δ-2*i-1+1 ≤ k+1 := by omega
  have a2 : k+1-δ-2*i-0+1 ≤ k+1 := by omega
  have b1 := Nat.mul_le_mul_left (p^i) a1
  have b2 := Nat.mul_le_mul_left (p^i) a2
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | omega | linarith [Nat.zero_le (p^i*(k+1))]

/-- Ramified bound for `1 ≤ δ ≤ e`: `L_p(e,δ,ram,c) ≤ 2e ∑_{i ≤ ⌊(e-δ)/2⌋} p^i`. -/
theorem ram_bound_gen (p e δ c : ℕ) (hδ : 1 ≤ δ) (hδe : δ ≤ e) :
    localSum p e δ .ram c ≤ 2*e * ∑ i ∈ range ((e-δ)/2+1), p^i := by
  refine (LocalMonotone.localSum_le_zero p e δ .ram c).trans ?_
  unfold localSum
  calc _ ≤ ∑ i ∈ range (e/2+1), 2*e*(if δ+2*i ≤ e then p^i else 0) :=
        sum_le_sum fun i _ => ram_row_gen p e δ i (by omega) hδ
    _ = 2*e * ∑ i ∈ range (e/2+1), (if δ+2*i ≤ e then p^i else 0) := by rw [mul_sum]
    _ = _ := by
      congr 1
      rw [← sum_filter]
      congr 1
      ext i; simp only [mem_filter, mem_range]; omega

/-- Geometric series at `2`: `∑_{i<n} 2^i ≤ 2^n`. -/
theorem geom_two (n : ℕ) : (∑ i ∈ range n, (2:ℝ)^i) ≤ 2^n := by
  have := OddKappa.geom_le (2:ℝ) n
  norm_num at this
  exact this

theorem sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Every dyadic candidate is at most `2((e+1)^2+4e) √2^e`. -/
theorem twoTerm_le (e u k : ℕ) (he : 1 ≤ e) :
    twoTerm e u k ≤ 2*(((e:ℝ)+1)^2+4*e) * (Real.sqrt 2)^e := by
  set s := Real.sqrt 2 with hs
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by norm_num)
  have hse : 0 ≤ s^e := by positivity
  have he0 : (0:ℝ) ≤ e := by positivity
  -- unramified part
  have hU : (unram 2 e (condTwo u k) : ℝ) ≤ 2*((e:ℝ)+1)^2 * s^e := by
    have h1 : (unram 2 e (condTwo u k) : ℝ) ≤ ((e:ℝ)+1)^2 * ∑ i ∈ range (e/2+1), (2:ℝ)^i := by
      exact_mod_cast OddKappa.unram_bound 2 e (condTwo u k) le_rfl
    have h2 : (∑ i ∈ range (e/2+1), (2:ℝ)^i) ≤ 2 * s^e :=
      calc (∑ i ∈ range (e/2+1), (2:ℝ)^i) ≤ 2^(e/2+1) := geom_two _
        _ = 2 * (s^2)^(e/2) := by rw [hs2]; ring
        _ = 2 * s^(2*(e/2)) := by rw [pow_mul]
        _ ≤ 2 * s^e := by gcongr; omega
    calc _ ≤ _ := h1
      _ ≤ ((e:ℝ)+1)^2 * (2 * s^e) := by gcongr
      _ = _ := by ring
  -- δ = 2 part
  have hR2 : (if 2 ≤ e then 2 * (localSum 2 e 2 .ram (condTwo ((u+1)%2) k) : ℝ) else 0) ≤
      4*e * s^e := by
    split_ifs with h2e
    · have h1 : (localSum 2 e 2 .ram (condTwo ((u+1)%2) k) : ℝ) ≤
          2*e * ∑ i ∈ range ((e-2)/2+1), (2:ℝ)^i := by
        exact_mod_cast ram_bound_gen 2 e 2 _ (by norm_num) h2e
      have h2 : (∑ i ∈ range ((e-2)/2+1), (2:ℝ)^i) ≤ s^e :=
        calc (∑ i ∈ range ((e-2)/2+1), (2:ℝ)^i) ≤ 2^((e-2)/2+1) := geom_two _
          _ = (s^2)^((e-2)/2+1) := by rw [hs2]
          _ = s^(2*((e-2)/2+1)) := by rw [pow_mul]
          _ ≤ s^e := by gcongr; omega
      calc 2 * (localSum 2 e 2 .ram (condTwo ((u+1)%2) k) : ℝ)
          ≤ 2 * (2*e * ∑ i ∈ range ((e-2)/2+1), (2:ℝ)^i) := by gcongr
        _ ≤ 2 * (2*e * s^e) := by gcongr
        _ = _ := by ring
    · positivity
  -- δ = 3 part, both twists
  have hR3 : (if 3 ≤ e then Real.sqrt 8 *
      max (localSum 2 e 3 .ram (twistEight u k 0)) (localSum 2 e 3 .ram (twistEight u k 1))
      else 0 : ℝ) ≤ 4*e * s^e := by
    split_ifs with h3e
    · have hc : ∀ c, (localSum 2 e 3 .ram c : ℝ) ≤ 2*e * s^(e-1) := by
        intro c
        have h1 : (localSum 2 e 3 .ram c : ℝ) ≤
            2*e * ∑ i ∈ range ((e-3)/2+1), (2:ℝ)^i := by
          exact_mod_cast ram_bound_gen 2 e 3 c (by norm_num) h3e
        have h2 : (∑ i ∈ range ((e-3)/2+1), (2:ℝ)^i) ≤ s^(e-1) :=
          calc (∑ i ∈ range ((e-3)/2+1), (2:ℝ)^i) ≤ 2^((e-3)/2+1) := geom_two _
            _ = (s^2)^((e-3)/2+1) := by rw [hs2]
            _ = s^(2*((e-3)/2+1)) := by rw [pow_mul]
            _ ≤ s^(e-1) := by gcongr; omega
        calc _ ≤ _ := h1
          _ ≤ 2*e * s^(e-1) := by gcongr
      have hm : ((max (localSum 2 e 3 .ram (twistEight u k 0))
          (localSum 2 e 3 .ram (twistEight u k 1)) : ℕ) : ℝ) ≤ 2*e * s^(e-1) := by
        rw [Nat.cast_max]
        exact max_le (hc _) (hc _)
      have hpow : s * s^(e-1) = s^e := by
        rw [← pow_succ']; congr 1; omega
      rw [sqrt8_eq]
      calc 2 * s * ((max (localSum 2 e 3 .ram (twistEight u k 0))
            (localSum 2 e 3 .ram (twistEight u k 1)) : ℕ) : ℝ)
          ≤ 2 * s * (2*e * s^(e-1)) := by gcongr
        _ = 4*e * (s * s^(e-1)) := by ring
        _ = 4*e * s^e := by rw [hpow]
    · positivity
  unfold twoTerm
  calc _ ≤ 2*((e:ℝ)+1)^2 * s^e + 4*e * s^e + 4*e * s^e := by
        have := add_le_add (add_le_add hU hR2) hR3
        convert this using 2
    _ = _ := by ring

/-- `Λ_2(e) ≤ 2((e+1)^2+4e) √2^e`. -/
theorem lam_two_le (e : ℕ) (he : 1 ≤ e) :
    lam 2 e ≤ 2*(((e:ℝ)+1)^2+4*e) * (Real.sqrt 2)^e := by
  unfold lam
  simp only [↓reduceIte]
  apply OddKappa.foldr_max_le
  · positivity
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact twoTerm_le e t.1 t.2 he

theorem result : Paper60.CMScanSpec.Goal.DyadicKappa := by
  intro e he
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hss : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hC := lam_two_le e he
  have hCnn : 0 ≤ 2*(((e:ℝ)+1)^2+4*e) * (Real.sqrt 2)^e := by positivity
  have hqe : (0:ℝ) < (2:ℝ)^e := by positivity
  have hpsi : (2:ℝ)^e ≤ ((2^e + 2^(e-1) : ℕ) : ℝ) := by
    push_cast
    have : (0:ℝ) ≤ (2:ℝ)^(e-1) := by positivity
    linarith
  unfold kappa
  rw [OddKappa.rpow_neg_half _ (by norm_num)]
  calc lam 2 e / ((2^e + 2^(e-1) : ℕ) : ℝ)
      ≤ (2*(((e:ℝ)+1)^2+4*e) * (Real.sqrt 2)^e) / ((2^e + 2^(e-1) : ℕ) : ℝ) := by
        gcongr
    _ ≤ (2*(((e:ℝ)+1)^2+4*e) * (Real.sqrt 2)^e) / (2:ℝ)^e :=
        div_le_div_of_nonneg_left hCnn hqe hpsi
    _ = 2*(((e:ℝ)+1)^2+4*e) * ((Real.sqrt 2)^e)⁻¹ := by
        have hqe' : (2:ℝ)^e = (Real.sqrt 2)^e * (Real.sqrt 2)^e := by
          rw [← mul_pow, hss]
        have hse : (Real.sqrt 2)^e ≠ 0 := by positivity
        rw [hqe']
        field_simp

end Paper60.CMScanWork.DyadicKappa
