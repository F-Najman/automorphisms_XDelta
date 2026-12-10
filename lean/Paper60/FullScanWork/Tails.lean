import Paper60.FullScanTargets
import Paper60.FullScanWork.Product
import Paper60.FullScanWork.SmallFactors
import Paper60.FullScanWork.SmallTail

/-! # Stage `Tails`

Every real candidate `n` (`2 ≤ n`, `G n ≥ 1`) has all exponents `< 60`, and every prime power
`p^e ∥ n` with `p ≥ 11` satisfies `p^e ≤ 10^40`.

Proof.  By `Product`, `(log n + 2)·K(n) ≤ 2 ∏_{p|n} θ(p, e_p)`, and `24/π ≤ 8`.  Every factor
obeys `θ(p,e) ≤ M(p)` with `M = 3.786, 2.491, 1.454, 1.146` at `2,3,5,7` (`SmallFactors` for
`e < 60`, `SmallTail` for `e ≥ 60`) and `M = 1` for `p ≥ 11` (Lemma 6.7), so the product of the
other factors is at most `∏ M ≤ 15.72`.  For a "bad" prime power `p^e` (`e ≥ 60`, or `p ≥ 11`
and `p^e > 10^40`) we show `θ(p,e) ≤ 2.3·10⁻⁴`:
* `e ≥ 60`, `p < 11`: `SmallTail`;
* `e ≥ 60`, `p ≥ 11`: `RatioEstimate`, monotonicity of `ratioBound` and `θ(p,1) < 1`;
* `e < 60`, `p ≥ 11`, `x = p^e > 10^40`: `OddKappa` gives `θ ≤ 4090·(1 + log √x)/√x ≤ 8.2·10⁻⁷`.
Moreover `p^e ≥ 2^60`, so `α(p,e) ≤ 2^{-59}` and (from `cusps² ≤ 4p^e`) `β(p,e) ≤ 2^{-29}`,
while all other `α`, `β` factors are at most `1`.  Hence
`G n ≤ 16·15.72·2.3·10⁻⁴ + 7·2^{-59} + 6·2^{-29} < 1`. -/

namespace Paper60.FullScanWork.Tails

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Analytic Finset Real

/-! ## The majorant `M` of `θ` -/

/-- Majorant of `θ(p, e)` for every prime `p` and `e ≥ 1`. -/
noncomputable def M (p : ℕ) : ℝ :=
  if p = 2 then 3786/1000 else if p = 3 then 2491/1000 else if p = 5 then 1454/1000
  else if p = 7 then 1146/1000 else 1

theorem one_le_M (p : ℕ) : 1 ≤ M p := by unfold M; split_ifs <;> norm_num

theorem small_primes {p : ℕ} (hp : p.Prime) (h11 : p < 11) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  interval_cases p <;> first | omega | (exfalso; norm_num at hp)

theorem theta_le_M {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : theta p e ≤ M p := by
  rcases Nat.lt_or_ge p 11 with h11 | h11
  · have hc := small_primes hp h11
    rcases Nat.lt_or_ge e 60 with h60 | h60
    · have := SmallFactors.result p e hp h11 he h60
      rcases hc with rfl | rfl | rfl | rfl <;> norm_num [M] at this ⊢ <;> linarith
    · rcases hc with rfl | rfl | rfl | rfl
      · have := SmallTail.theta_two_tail h60; norm_num [M]; linarith
      · have := SmallTail.theta_odd_tail hp (by norm_num) (by norm_num) h60; norm_num [M]; linarith
      · have := SmallTail.theta_odd_tail hp (by norm_num) (by norm_num) h60; norm_num [M]; linarith
      · have := SmallTail.theta_odd_tail hp (by norm_num) (by norm_num) h60; norm_num [M]; linarith
  · have := (CMScanWork.Lemma67.result p e hp h11 he).1
    have hM : M p = 1 := by
      unfold M
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    linarith

/-- The four small primes. -/
def T : Finset ℕ := {2, 3, 5, 7}

theorem prod_M_le (S : Finset ℕ) : ∏ p ∈ S, M p ≤ 1572/100 := by
  classical
  have hM0 : ∀ p, 0 ≤ M p := fun p => le_trans zero_le_one (one_le_M p)
  have h1 : ∏ p ∈ S, M p ≤ ∏ p ∈ S ∪ T, M p := by
    rw [← Finset.prod_sdiff (Finset.subset_union_left : S ⊆ S ∪ T)]
    have h : 1 ≤ ∏ p ∈ (S ∪ T) \ S, M p := by
      calc (1:ℝ) = ∏ p ∈ (S ∪ T) \ S, (1:ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => one_le_M p)
    have h0 : 0 ≤ ∏ p ∈ S, M p := Finset.prod_nonneg (fun p _ => hM0 p)
    nlinarith
  have h2 : ∏ p ∈ S ∪ T, M p = ∏ p ∈ T, M p := by
    symm
    apply Finset.prod_subset Finset.subset_union_right
    intro p _ hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    unfold M
    rw [if_neg hp.1, if_neg hp.2.1, if_neg hp.2.2.1, if_neg hp.2.2.2]
  rw [h2] at h1
  refine h1.trans (le_of_eq_of_le ?_ (show (3786/1000 * (2491/1000 * (1454/1000 * 1146/1000)) : ℝ)
    ≤ 1572/100 by norm_num))
  simp [T, M, Finset.prod_insert]
  ring

/-! ## Small `θ` at a bad prime power -/

theorem ratioBound_sixty {q : ℕ} (h11 : 11 ≤ q) : ratioBound q 60 ≤ 23/100000 := by
  have hq : (11:ℝ) ≤ q := by exact_mod_cast h11
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hr : (q:ℝ) ^ (-(((60:ℕ):ℝ) - 1) / 2) ≤ (q:ℝ) ^ (-((29:ℕ):ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  rw [Real.rpow_neg hq0.le, Real.rpow_natCast] at hr
  have h29 : ((q:ℝ) ^ 29)⁻¹ ≤ ((11:ℝ) ^ 29)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq 29)
  have hX0 : 0 ≤ (q:ℝ) ^ (-(((60:ℕ):ℝ) - 1) / 2) := Real.rpow_nonneg hq0.le _
  unfold ratioBound
  have hc : (11/10 : ℝ) * ((60:ℕ):ℝ) * ((((60:ℕ):ℝ))^2 + 4*((60:ℕ):ℝ) + 1) = 253506 := by norm_num
  rw [hc]
  have : (253506:ℝ) * ((11:ℝ) ^ 29)⁻¹ ≤ 23/100000 := by norm_num
  nlinarith

/-- Exponent at least `60`. -/
theorem theta_large_exp {p e : ℕ} (hp : p.Prime) (he : 60 ≤ e) : theta p e ≤ 23/100000 := by
  rcases Nat.lt_or_ge p 11 with h11 | h11
  · rcases small_primes hp h11 with rfl | h
    · exact SmallTail.theta_two_tail he
    · have := SmallTail.theta_odd_tail hp (by omega) (by omega) he; linarith
  · have hR := CMScanWork.RatioEstimate.result p e hp h11 (by omega)
    have hmono := ratioBound_le_of_le (q := p) h11 (show 2 ≤ 60 by norm_num) he
    have hθ1 := (CMScanWork.Lemma67.result p 1 hp h11 le_rfl).1
    have h0 := CMScanWork.Lemma67.theta_nonneg p 1 (by omega)
    have h60 := ratioBound_sixty h11
    have hR0 : 0 ≤ ratioBound p 60 := by
      unfold ratioBound; have : (0:ℝ) ≤ (p:ℝ) := by positivity
      have := Real.rpow_nonneg this (-(((60:ℕ):ℝ) - 1) / 2); positivity
    calc theta p e ≤ ratioBound p e * theta p 1 := hR
      _ ≤ ratioBound p 60 * 1 := mul_le_mul hmono hθ1.le h0 hR0
      _ ≤ 23/100000 := by linarith

/-- Prime `q ≥ 11`, exponent `< 60` and `q^e > 10^40`. -/
theorem theta_large_pow {q e : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (he : 1 ≤ e) (he60 : e < 60)
    (hx : 10^40 < q^e) : theta q e ≤ 23/100000 := by
  have hk := CMScanWork.OddKappa.result q e hq (by omega) he
  have hq0 : (0:ℝ) ≤ q := by positivity
  have hq11 : (11:ℝ) ≤ q := by exact_mod_cast h11
  rw [CMScanWork.OddKappa.rpow_neg_half _ hq0] at hk
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 < (Real.sqrt q) ^ e := by positivity
  have hss : (Real.sqrt q) ^ e * (Real.sqrt q) ^ e = (q:ℝ) ^ e := by
    rw [← mul_pow, Real.mul_self_sqrt hq0]
  have hlogs : (e:ℝ) * Real.log q / 2 = Real.log ((Real.sqrt q) ^ e) := by
    rw [Real.log_pow, Real.log_sqrt hq0]; ring
  rw [theta_eq, hlogs]
  generalize (Real.sqrt q) ^ e = s at hk hs0 hss
  have hx' : (10:ℝ)^40 < (q:ℝ)^e := by exact_mod_cast hx
  have hs20 : (10:ℝ)^20 ≤ s := by
    by_contra h; push_neg at h; nlinarith
  have ht0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have htt : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
  have ht : (10:ℝ)^10 ≤ Real.sqrt s := by
    rw [Real.le_sqrt (by positivity) hs0.le]; norm_num at hs20 ⊢; linarith
  have hlog : Real.log s ≤ 2 * (Real.sqrt s - 1) := by
    conv_lhs => rw [← htt]
    rw [Real.log_mul ht0.ne' ht0.ne']
    have := Real.log_le_sub_one_of_pos ht0; linarith
  generalize Real.sqrt s = t at ht0 htt ht hlog
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg (by nlinarith)
  have hfrac : (((e:ℝ)+1)^2+2*e)/(1-1/(q:ℝ)) ≤ 4090 := by
    have hq' : 1/(q:ℝ) ≤ 1/11 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hpos : 0 < 1 - 1/(q:ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have he' : (e:ℝ) ≤ 59 := by exact_mod_cast (show e ≤ 59 by omega)
    have he0 : (0:ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith
  have hk' : kappa q e ≤ 4090 * s⁻¹ :=
    hk.trans (mul_le_mul_of_nonneg_right hfrac (inv_nonneg.mpr hs0.le))
  have hk0 := kappa_nonneg q e
  calc kappa q e * (1 + Real.log s) ≤ (4090 * s⁻¹) * (2 * t) :=
        mul_le_mul hk' (by linarith) (by linarith) (by positivity)
    _ = 8180 / t := by rw [← htt]; field_simp; ring
    _ ≤ 8180 / 10^10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    _ ≤ 23/100000 := by norm_num

/-! ## The `α` and `β` factors at a large prime power -/

theorem cuspsF_sq_le {q : ℕ} (hq : 1 ≤ q) (e : ℕ) : cuspsF q e * cuspsF q e ≤ 4 * q ^ e := by
  unfold cuspsF
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [if_neg (by omega), if_neg (by omega), show 2 * (k+1) / 2 = k + 1 by omega,
        show k + 1 - 1 = k by omega]
      have h1 : q ^ k ≤ q ^ (k+1) := Nat.pow_le_pow_right hq (by omega)
      have h2 : q ^ (2 * (k+1)) = q^(k+1) * q^(k+1) := by rw [← pow_add]; ring_nf
      rw [h2]
      have h3 : q ^ (k+1) + q ^ k ≤ 2 * q ^ (k+1) := by omega
      calc (q ^ (k+1) + q ^ k) * (q ^ (k+1) + q ^ k) ≤ (2 * q ^ (k+1)) * (2 * q ^ (k+1)) :=
            Nat.mul_le_mul h3 h3
        _ = 4 * (q ^ (k+1) * q ^ (k+1)) := by ring
  · rw [if_neg (by omega), if_pos (by omega), show (2*m+1)/2 = m by omega]
    have h1 : q ^ (2*m+1) = q^m * q^m * q := by rw [← pow_add, ← pow_succ]; ring_nf
    rw [h1]
    have : q^m * q^m * 1 ≤ q^m * q^m * q := Nat.mul_le_mul_left _ hq
    nlinarith

theorem psiF_ge (q e : ℕ) : q ^ e ≤ psiF q e := by unfold psiF; omega

theorem βf_le {q e : ℕ} (hq : q.Prime) (hx : 2^60 ≤ q^e) : βf q e ≤ 2 / 2^30 := by
  rw [βf_eq hq]
  have hc := cuspsF_sq_le hq.one_lt.le e
  have hψ := psiF_ge q e
  have key : 2^30 * cuspsF q e ≤ 2 * psiF q e := by
    have : (2^30 * cuspsF q e) * (2^30 * cuspsF q e) ≤ (2 * psiF q e) * (2 * psiF q e) := by
      calc (2^30 * cuspsF q e) * (2^30 * cuspsF q e) = 2^60 * (cuspsF q e * cuspsF q e) := by ring
        _ ≤ 2^60 * (4 * q^e) := Nat.mul_le_mul_left _ hc
        _ ≤ q^e * (4 * q^e) := Nat.mul_le_mul_right _ hx
        _ ≤ psiF q e * (4 * psiF q e) := Nat.mul_le_mul hψ (Nat.mul_le_mul_left _ hψ)
        _ = (2 * psiF q e) * (2 * psiF q e) := by ring
    exact Nat.mul_self_le_mul_self_iff.mp this
  have hpos : (0:ℝ) < psiF q e := by exact_mod_cast psiF_pos hq.pos e
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have : ((2^30 * cuspsF q e : ℕ) : ℝ) ≤ ((2 * psiF q e : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this; linarith

theorem αf_le {q e : ℕ} (hx : 2^60 ≤ q^e) : αf q e ≤ 2 / 2^60 := by
  rw [αf_eq]
  have : ((2:ℝ)^60) ≤ (psiF q e : ℝ) := by exact_mod_cast hx.trans (psiF_ge q e)
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this

/-! ## The global estimate -/

theorem G_le_bad {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p ∈ n.primeFactors) {ε : ℝ}
    (hε : theta p (n.factorization p) ≤ ε) (hx : 2^60 ≤ p ^ n.factorization p) :
    G n ≤ 16 * (1572/100) * ε + 7 * (2 / 2^60) + 6 * (2 / 2^30) := by
  classical
  have hmem : ∀ q ∈ n.primeFactors, q.Prime ∧ 1 ≤ n.factorization q := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors hq)⟩
  have hmem' : ∀ q ∈ n.primeFactors.erase p, q.Prime ∧ 1 ≤ n.factorization q :=
    fun q hq => hmem q (Finset.mem_of_mem_erase hq)
  rw [G_eq]
  have hK0 := PFκ_nonneg n
  have hprod := Product.result n hn
  have hθ : PF κf n * ∏ q ∈ n.primeFactors, (1 + (n.factorization q : ℝ) * Real.log q / 2) =
      ∏ q ∈ n.primeFactors, theta q (n.factorization q) := by
    unfold PF κf; rw [← Finset.prod_mul_distrib]; rfl
  have hθ0 : 0 ≤ theta p (n.factorization p) :=
    CMScanWork.Lemma67.theta_nonneg p _ (hmem p hp).1.one_lt.le
  have hθle : ∏ q ∈ n.primeFactors, theta q (n.factorization q) ≤ ε * (1572/100) := by
    rw [← Finset.mul_prod_erase _ _ hp]
    have h1 : ∏ q ∈ n.primeFactors.erase p, theta q (n.factorization q) ≤
        ∏ q ∈ n.primeFactors.erase p, M q :=
      Finset.prod_le_prod₀
        (fun q hq => CMScanWork.Lemma67.theta_nonneg q _ (hmem' q hq).1.one_lt.le)
        (fun q hq => theta_le_M (hmem' q hq).1 (hmem' q hq).2)
    have h2 := prod_M_le (n.primeFactors.erase p)
    have h4 : 0 ≤ ∏ q ∈ n.primeFactors.erase p, theta q (n.factorization q) :=
      Finset.prod_nonneg (fun q hq => CMScanWork.Lemma67.theta_nonneg q _ (hmem' q hq).1.one_lt.le)
    exact mul_le_mul hε (h1.trans h2) h4 (hθ0.trans hε)
  have hcG : cG ≤ 8 := by
    unfold cG; rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have hL : 0 ≤ Real.log n + 2 := by have := log_nat_nonneg n; linarith
  have hmain : cG * (Real.log n + 2) * PF κf n ≤ 16 * (1572/100) * ε := by
    have a1 : (Real.log n + 2) * PF κf n ≤ 2 * (ε * (1572/100)) := by
      calc (Real.log n + 2) * PF κf n
          ≤ (2 * ∏ q ∈ n.primeFactors, (1 + (n.factorization q : ℝ) * Real.log q / 2)) *
              PF κf n := mul_le_mul_of_nonneg_right hprod hK0
        _ = 2 * ∏ q ∈ n.primeFactors, theta q (n.factorization q) := by rw [← hθ]; ring
        _ ≤ 2 * (ε * (1572/100)) := by linarith
    have a0 : 0 ≤ (Real.log n + 2) * PF κf n := mul_nonneg hL hK0
    calc cG * (Real.log n + 2) * PF κf n = cG * ((Real.log n + 2) * PF κf n) := by ring
      _ ≤ 8 * (2 * (ε * (1572/100))) := mul_le_mul hcG a1 a0 (by norm_num)
      _ = 16 * (1572/100) * ε := by ring
  have hA : PF αf n ≤ 2 / 2^60 := by
    unfold PF
    rw [← Finset.mul_prod_erase _ _ hp]
    have h1 : ∏ q ∈ n.primeFactors.erase p, αf q (n.factorization q) ≤ 1 :=
      Finset.prod_le_one₀ (fun q _ => αf_nonneg _ _)
        (fun q hq => αf_le_one (hmem' q hq).1.pos (hmem' q hq).2)
    have h0 : 0 ≤ ∏ q ∈ n.primeFactors.erase p, αf q (n.factorization q) :=
      Finset.prod_nonneg (fun q _ => αf_nonneg _ _)
    calc αf p (n.factorization p) * ∏ q ∈ n.primeFactors.erase p, αf q (n.factorization q)
        ≤ (2 / 2^60) * 1 := mul_le_mul (αf_le hx) h1 h0 (by norm_num)
      _ = 2 / 2^60 := mul_one _
  have hB : PF βf n ≤ 2 / 2^30 := by
    unfold PF
    rw [← Finset.mul_prod_erase _ _ hp]
    have h1 : ∏ q ∈ n.primeFactors.erase p, βf q (n.factorization q) ≤ 1 :=
      Finset.prod_le_one₀ (fun q _ => βf_nonneg _ _)
        (fun q hq => βf_le_one (hmem' q hq).1 (hmem' q hq).2)
    have h0 : 0 ≤ ∏ q ∈ n.primeFactors.erase p, βf q (n.factorization q) :=
      Finset.prod_nonneg (fun q _ => βf_nonneg _ _)
    calc βf p (n.factorization p) * ∏ q ∈ n.primeFactors.erase p, βf q (n.factorization q)
        ≤ (2 / 2^30) * 1 := mul_le_mul (βf_le (hmem p hp).1 hx) h1 h0 (by norm_num)
      _ = 2 / 2^30 := mul_one _
  linarith

theorem G_lt_one {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors)
    (hε : theta p (n.factorization p) ≤ 23/100000) (hx : 2^60 ≤ p ^ n.factorization p) :
    G n < 1 := by
  have h := G_le_bad hn hp hε hx
  have : 16 * (1572/100) * (23/100000 : ℝ) + 7 * (2 / 2^60) + 6 * (2 / 2^30) < 1 := by norm_num
  linarith

theorem result : Paper60.FullScanSpec.Goal.Tails := by
  intro n hn p hp
  obtain ⟨hn2, hG⟩ := hn
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ n.factorization p :=
    hprime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  have hexp : n.factorization p < 60 := by
    by_contra h
    push_neg at h
    have hx : 2^60 ≤ p ^ n.factorization p :=
      (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.pow_le_pow_left hprime.two_le _)
    have := G_lt_one hn2 hp (theta_large_exp hprime h) hx
    linarith
  refine ⟨hexp, fun h11 => ?_⟩
  by_contra h
  push_neg at h
  have hx : 2^60 ≤ p ^ n.factorization p := le_trans (by norm_num) h.le
  have := G_lt_one hn2 hp (theta_large_pow hprime h11 he1 hexp h) hx
  linarith

end Paper60.FullScanWork.Tails
