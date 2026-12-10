import Paper60.FullScanTargets
import Paper60.FullScanWork.Disc69

/-! # UnitParity: the unit correction vanishes on globally even selections

`localWeighted p e D c true` is the local factor of the unit correction (C: `Ehat(…,corr=1)`).
Only ideals dividing `(2)` contribute (`dividesTwo`), so their rational conductor part
`(norms t i j).1` is `0` at odd `p` and `≤ 1` at `p = 2` (`norms_two`). Hence the factor vanishes
as soon as the cutoff `s = conductorCutoff p D c` is `≥ 1` at odd `p` or `≥ 2` at `p = 2`
(`lw_zero`); no splitting/valuation information is needed.

If the product over `p ∣ n` is nonzero, the local types therefore force
* odd `p ∤ D`: `c = 0` (trivial type), parity `false`;
* odd `p ∣ D`: `c = 3` (the quadratic type of conductor one), parity `p ≡ 3 (mod 4)`;
* `p = 2`, `D` odd: `u = 0, k = 0`, parity `false`;
* `p = 2`, `D = 4d`: `u = 1, k = 0`, parity `true`;
* `p = 2`, `D = 8d`: `k = 1`, `u ≡ sign`, parity `sign = [d ≡ 1 (mod 4)]` — i.e. the selection
  at 2 is exactly the conductor-eight twist matching `χ_{-D}` (C: `up = n3%2==0`).
The total parity is then that of the odd character `χ_{-D}`: with `d` the odd part of `D`,
`#{p ∣ d : p ≡ 3 (mod 4)} ≡ [d ≡ 3 (mod 4)]` (`sum_mod_two`), and in each of the three
fundamental shapes the sum is odd. So no even selection has a nonzero correction.
The hypothesis `4 < D` is not used. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Paper60.FullScanWork.UnitParity

open Paper60.CMScanSpec Paper60.FullScanSpec Finset

theorem norms_zero (t : Splitting) : (norms t 0 0).1 = 0 := by
  cases t <;> simp [norms]

theorem norms_two (t : Splitting) (i j : ℕ)
    (h : (norms t i j).2 ≤ 1 ∨ (t = .split ∧ i = 1 ∧ j = 1) ∨ (t = .inert ∧ i = 1) ∨
      (t = .ram ∧ i = 2)) : (norms t i j).1 ≤ 1 := by
  cases t <;> simp [norms] at h ⊢ <;> omega

/-- The corrected local Möbius sum vanishes for a large cutoff. -/
theorem exact_zero (p : ℕ) (t : Splitting) (x y s : ℕ)
    (hs : if p = 2 then 2 ≤ s else 1 ≤ s) : localExact p t x y s true = 0 := by
  unfold localExact
  apply sum_eq_zero; intro dx _; apply sum_eq_zero; intro dy _
  dsimp only
  rw [if_neg]
  rintro ⟨-, -, hle, hc⟩
  simp only [Bool.true_eq_false, false_or] at hc
  by_cases hp : p = 2
  · rw [if_pos hp] at hs
    rw [if_neg (by simpa using hp)] at hc
    have := norms_two t (x-dx) (y-dy) hc
    omega
  · rw [if_neg hp] at hs
    rw [if_pos hp] at hc
    rw [hc.1, hc.2, norms_zero] at hle
    omega

theorem lw_zero (p e D c : ℕ)
    (hs : if p = 2 then 2 ≤ conductorCutoff p D c else 1 ≤ conductorCutoff p D c) :
    localWeighted p e D c true = 0 := by
  unfold localWeighted
  dsimp only
  apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
  split_ifs
  · rw [exact_zero p _ x y _ hs, mul_zero]
  · rfl

theorem mem_oddTypes_true {p e a : ℕ} (h : (a, true) ∈ oddTypes p e) : a = 1 := by
  simp only [oddTypes, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at h
  split_ifs at h <;> simp_all

/-- Parity forced at an odd prime by a nonzero corrected factor. -/
theorem odd_forced {p e D c : ℕ} {b : Bool} (hp : p ≠ 2) (hl : localType p e c)
    (hb : parityAllowed p c b) (hne : localWeighted p e D c true ≠ 0) :
    b.toNat = if p ∣ D then (if p % 4 = 3 then 1 else 0) else 0 := by
  have hs : conductorCutoff p D c = 0 := by
    by_contra h
    exact hne (lw_zero p e D c (by rw [if_neg hp]; omega))
  unfold localType at hl
  rw [if_neg hp] at hl
  unfold parityAllowed at hb
  rw [if_neg hp] at hb
  unfold conductorCutoff at hs
  simp only [if_neg hp] at hs
  by_cases hD : p ∣ D
  · rw [if_pos hD] at hs ⊢
    have hc1 : c % 2 = 1 := by
      by_contra h; rw [if_neg h] at hs; omega
    have h1 := mem_oddTypes_true (by simpa [hc1] using hl)
    have hc : c = 3 := by omega
    subst hc
    simp at hb
    subst hb
    by_cases h3 : p % 4 = 3 <;> simp [h3]
  · rw [if_neg hD] at hs ⊢
    have hc : c = 0 := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      · omega
      · have := mem_oddTypes_true (by simpa [h] using hl); omega
    subst hc
    simp at hb
    simp [hb]

/-- Parity forced at `2` by a nonzero corrected factor (both conductor-eight twists). -/
theorem two_forced {e D c : ℕ} {b : Bool} (hb : parityAllowed 2 c b)
    (hne : localWeighted 2 e D c true ≠ 0) :
    b.toNat = if D % 8 = 0 then (if D / 8 % 4 = 1 then 1 else 0)
      else if D % 4 = 0 then 1 else 0 := by
  have hs : conductorCutoff 2 D c ≤ 1 := by
    by_contra h
    exact hne (lw_zero 2 e D c (by rw [if_pos rfl]; omega))
  unfold parityAllowed at hb
  simp only [if_pos] at hb
  subst hb
  unfold conductorCutoff at hs
  simp only [if_pos] at hs
  by_cases h8 : D % 8 = 0
  · simp only [if_pos h8] at hs ⊢
    unfold twistEight at hs
    by_cases hs1 : D / 8 % 4 = 1
    · simp only [if_pos hs1] at hs ⊢
      split_ifs at hs <;> rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp_all
    · simp only [if_neg hs1] at hs ⊢
      split_ifs at hs <;> rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp_all
  · simp only [if_neg h8] at hs ⊢
    unfold condTwo at hs
    by_cases h4 : D % 4 = 0
    · simp only [if_pos h4] at hs ⊢
      split_ifs at hs <;> rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp_all
    · simp only [if_neg h4] at hs ⊢
      split_ifs at hs <;> rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp_all

/-- Product of odd numbers mod 4 is determined by the parity of the number of `3 mod 4` factors. -/
theorem prod_mod_four (S : Finset ℕ) (h : ∀ p ∈ S, p % 2 = 1) :
    (∏ p ∈ S, p) % 4 =
      if (∑ p ∈ S, if p % 4 = 3 then 1 else 0) % 2 = 1 then 3 else 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, Nat.mul_mod, ih (fun p hp => h p (mem_insert_of_mem hp))]
    have ha2 := h a (mem_insert_self a S)
    have : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases this with h4 | h4 <;> rw [h4] <;>
      split_ifs <;> omega

theorem sum_mod_two {d : ℕ} (hd : Odd d) (hsq : Squarefree d) :
    (∑ p ∈ d.primeFactors, if p % 4 = 3 then 1 else 0) % 2 = if d % 4 = 3 then 1 else 0 := by
  have hprod := prod_mod_four d.primeFactors (fun p hp => by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have := Nat.odd_iff.mp (Odd.of_dvd_nat hd hpd); omega)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod
  split_ifs at hprod with h <;> rw [hprod] <;> split_ifs <;> omega

/-- The conductor-eight twist sign of the frozen spec (`D/8 % 4 = 1` for `D = 8d`) agrees with
the C implementation's `up = (n3 % 2 == 0)`, `n3 = #{p ∣ d : p ≡ 3 (mod 4)}`. -/
theorem twist_sign_matches_C {d : ℕ} (hd : Odd d) (hsq : Squarefree d) :
    (8*d / 8 % 4 = 1) ↔ (∑ p ∈ d.primeFactors, if p % 4 = 3 then 1 else 0) % 2 = 0 := by
  rw [Nat.mul_div_cancel_left d (by norm_num)]
  have h := sum_mod_two hd hsq
  have h2 := Nat.odd_iff.mp hd
  split_ifs at h <;> omega

theorem result : Goal.UnitParity := by
  intro n D hn hDn _hD4 hfund c ⟨hloc, b, hpar, heven⟩
  by_contra hne
  have hfac : ∀ p ∈ n.primeFactors,
      localWeighted p (n.factorization p) D (c p) true ≠ 0 :=
    fun p hp h0 => hne (prod_eq_zero hp h0)
  have hn0 : n ≠ 0 := by omega
  obtain ⟨d, hdodd, hdsq, hcases⟩ := (Disc69.fund_iff D).mp hfund
  have hd2 := Nat.odd_iff.mp hdodd
  -- D = k * d with k ∈ {1,4,8}
  obtain ⟨k, hk, hDk⟩ : ∃ k, (k = 1 ∨ k = 4 ∨ k = 8) ∧ D = k * d := by
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨4, Or.inr (Or.inl rfl), h⟩
    · exact ⟨8, Or.inr (Or.inr rfl), h⟩
  have hdn : d ∣ n := Dvd.dvd.trans (Dvd.intro_left k hDk.symm) hDn
  have hoddDvd : ∀ p, p.Prime → p ≠ 2 → (p ∣ D ↔ p ∣ d) := by
    intro p hp hp2
    rw [hDk]
    have hp2' : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hcop : Nat.Coprime p k := by
      rcases hk with rfl | rfl | rfl
      · simp
      · simpa using Nat.Coprime.pow_right 2 hp2'
      · simpa using Nat.Coprime.pow_right 3 hp2'
    exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => Dvd.dvd.mul_left h k⟩
  set β : ℕ := if D % 8 = 0 then (if D / 8 % 4 = 1 then 1 else 0)
      else if D % 4 = 0 then 1 else 0 with hβ
  have hsum : ∑ p ∈ n.primeFactors, (b p).toNat =
      ∑ p ∈ n.primeFactors, ((if p = 2 then β else 0) +
        (if p ∈ d.primeFactors then (if p % 4 = 3 then 1 else 0) else 0)) := by
    apply sum_congr rfl
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      have hnd : (2:ℕ) ∉ d.primeFactors := fun h =>
        by have := Nat.dvd_of_mem_primeFactors h; omega
      rw [two_forced (hpar 2 hp) (hfac 2 hp), if_pos rfl, if_neg hnd]; simp [hβ]
    · have hpp := Nat.prime_of_mem_primeFactors hp
      rw [odd_forced hp2 (hloc p hp) (hpar p hp) (hfac p hp), if_neg hp2, zero_add]
      have : p ∣ D ↔ p ∈ d.primeFactors := by
        rw [hoddDvd p hpp hp2, Nat.mem_primeFactors]
        exact ⟨fun h => ⟨hpp, h, by omega⟩, fun h => h.2.1⟩
      by_cases h : p ∣ D
      · rw [if_pos h, if_pos (this.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
  rw [hsum, sum_add_distrib, sum_ite_eq', sum_ite_mem,
    inter_eq_right.mpr (Nat.primeFactors_mono hdn hn0)] at heven
  have hpm := sum_mod_two hdodd hdsq
  have h2mem : 2 ∣ D → 2 ∈ n.primeFactors := fun h =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h.trans hDn, hn0⟩
  rcases hcases with ⟨h, h3⟩ | ⟨h, h1⟩ | h
  · subst h
    have hb : β = 0 := by simp only [hβ]; split_ifs <;> omega
    rw [hb] at heven
    split_ifs at heven hpm <;> omega
  · have hb : β = 1 := by simp only [hβ]; split_ifs <;> omega
    rw [hb, if_pos (h2mem ⟨2*d, by omega⟩)] at heven
    split_ifs at hpm <;> omega
  · have hb : β = if d % 4 = 1 then 1 else 0 := by
      simp only [hβ]
      have : D / 8 = d := by omega
      rw [this]; split_ifs <;> omega
    rw [hb, if_pos (h2mem ⟨4*d, by omega⟩)] at heven
    split_ifs at heven hpm <;> omega

end Paper60.FullScanWork.UnitParity
