import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Gonality bounds on the level (Lemma 7.2)

The Dedekind psi function is expressed by its prime-power factors. The large-prime
argument uses Bertrand's postulate. The remaining comparisons are decided in the
kernel over a bounded interval.
-/

namespace Paper60.Levels

open Finset
open scoped BigOperators

/-- Dedekind's psi function (N \prod_{p \mid N} (1 + 1/p)) at a positive level. -/
def psi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

/-- The factorization formula agrees with the rational product used in the paper. -/
theorem psi_eq_rational_product {n : ℕ} (hn : n ≠ 0) :
    (psi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) := by
  calc
    (psi n : ℚ) = ∏ p ∈ n.primeFactors,
        ((p : ℚ) ^ n.factorization p) * (1 + 1 / (p : ℚ)) := by
      unfold psi
      push_cast
      apply Finset.prod_congr rfl
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
      have he := hpprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      conv_rhs => rw [show n.factorization p = (n.factorization p - 1) + 1 by omega, pow_succ]
      field_simp
    _ = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

theorem le_psi {n : ℕ} (hn : n ≠ 0) : n ≤ psi n := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_le_prod
  intro p hp
  have he : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
  conv_lhs => rw [show n.factorization p = (n.factorization p - 1) + 1 by omega, pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.le_succ p)

private theorem exists_prime_not_dvd {n : ℕ} (hn : n ≠ 0) :
    ∃ p, p.Prime ∧ ¬p ∣ n ∧ p ≤ 2 * n := by
  obtain ⟨p, hp, hnlt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  exact ⟨p, hp, fun h => (not_le_of_gt hnlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h), hple⟩

private def findMissing (n start : ℕ) : ℕ → ℕ
  | 0 => start
  | fuel + 1 =>
    if start.Prime ∧ ¬start ∣ n then start else findMissing n (start + 1) fuel

/-- The least prime not dividing a positive level. The value at zero is unused. -/
def leastMissingPrime (n : ℕ) : ℕ :=
  findMissing n 0 (2 * n + 1)

private theorem findMissing_eq {n p start fuel : ℕ}
    (hlo : start ≤ p) (hhi : p < start + fuel) (hp : p.Prime ∧ ¬p ∣ n)
    (hmin : ∀ q < p, ¬(q.Prime ∧ ¬q ∣ n)) : findMissing n start fuel = p := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    rcases lt_or_eq_of_le hlo with hlt | rfl
    · rw [findMissing, ite_eq_right (hmin start hlt)]
      exact ih (by omega) (by omega)
    · rw [findMissing, ite_eq_left hp]

private theorem leastMissingPrime_eq_find {n : ℕ} (hn : n ≠ 0) :
    leastMissingPrime n =
      Nat.find (show ∃ p, p.Prime ∧ ¬p ∣ n from
        (exists_prime_not_dvd hn).imp fun _ h => ⟨h.1, h.2.1⟩) := by
  let hfound : ∃ p, p.Prime ∧ ¬p ∣ n :=
    (exists_prime_not_dvd hn).imp fun _ h => ⟨h.1, h.2.1⟩
  change findMissing n 0 (2 * n + 1) = Nat.find hfound
  obtain ⟨p, hp, hpd, hple⟩ := exists_prime_not_dvd hn
  have hfind := Nat.find_min' hfound ⟨hp, hpd⟩
  exact findMissing_eq (Nat.zero_le _) (by omega) (Nat.find_spec hfound)
    (fun _ h => Nat.find_min hfound h)

theorem leastMissingPrime_spec {n : ℕ} (hn : n ≠ 0) :
    (leastMissingPrime n).Prime ∧ ¬leastMissingPrime n ∣ n := by
  rw [leastMissingPrime_eq_find hn]
  exact Nat.find_spec (p := fun p : ℕ => p.Prime ∧ ¬p ∣ n) _

theorem dvd_of_prime_lt_leastMissingPrime {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hlt : p < leastMissingPrime n) : p ∣ n := by
  rw [leastMissingPrime_eq_find hn] at hlt
  by_contra hnd
  exact Nat.find_min _ hlt ⟨hp, hnd⟩

private def primesBelow (p : ℕ) : Finset ℕ :=
  (range p).filter Nat.Prime

private def primorialPsi (p : ℕ) : ℕ :=
  ∏ q ∈ primesBelow p, (q + 1)

private theorem primorialPsi_le_psi {n : ℕ} (hn : n ≠ 0) :
    primorialPsi (leastMissingPrime n) ≤ psi n := by
  unfold primorialPsi psi
  have hsubset : primesBelow (leastMissingPrime n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hlt, hprime⟩ := Finset.mem_filter.mp hp
    exact (Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_of_prime_lt_leastMissingPrime hn hprime (Finset.mem_range.mp hlt), hn⟩)
  apply (Finset.prod_le_prod_of_subset_of_one_le hsubset ?_).trans
  · apply Finset.prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    exact le_mul_of_one_le_left' (Nat.one_le_pow _ _ this)
  · intro p _ _
    omega

private theorem primorialPsi_bound (p : ℕ) (hp : p.Prime) (hlarge : 13 ≤ p) :
    1600 * (p + 1) < 7 * primorialPsi p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hbase : p = 13
    · subst p
      decide +kernel
    · have h13 : 13 ∈ primesBelow p := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by decide⟩
      let S := primesBelow p
      have hS : S.Nonempty := ⟨13, h13⟩
      let q := S.max' hS
      have hq : q ∈ primesBelow p := Finset.max'_mem S hS
      obtain ⟨hq_lt, hq_prime⟩ := Finset.mem_filter.mp hq
      have hqp : q < p := Finset.mem_range.mp hq_lt
      have hq13 : 13 ≤ q := Finset.le_max' S 13 h13
      obtain ⟨r, hr_prime, hqr, hr_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul q hq_prime.ne_zero
      have hpr : p ≤ r := by
        by_contra! hrp
        have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrp, hr_prime⟩
        exact (not_lt_of_ge (Finset.le_max' S r hrS)) hqr
      have hp_le : p ≤ 2 * q := hpr.trans hr_le
      have hsplit : primesBelow p = insert q (primesBelow q) := by
        ext t
        simp only [primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · intro ⟨htp, htprime⟩
          have hts : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htp, htprime⟩
          have htq := Finset.le_max' S t hts
          rcases lt_or_eq_of_le htq with htq | heq
          · exact Or.inr ⟨htq, htprime⟩
          · exact Or.inl heq
        · rintro (rfl | ⟨htq, htprime⟩)
          · exact ⟨hqp, hq_prime⟩
          · exact ⟨htq.trans hqp, htprime⟩
      have hq_not_mem : q ∉ primesBelow q := by simp [primesBelow]
      rw [primorialPsi, hsplit, Finset.prod_insert hq_not_mem]
      have hprev := ih q hqp hq_prime hq13
      have hgrowth : p + 1 ≤ (q + 1) * (q + 1) := by nlinarith
      calc
        1600 * (p + 1) ≤ 1600 * ((q + 1) * (q + 1)) := Nat.mul_le_mul_left _ hgrowth
        _ < (q + 1) * (7 * primorialPsi q) := by
          rw [show 1600 * ((q + 1) * (q + 1)) = (q + 1) * (1600 * (q + 1)) by ring]
          exact Nat.mul_lt_mul_of_pos_left hprev (by omega)
        _ = 7 * ((q + 1) * primorialPsi q) := by ring

/-- Lemma 7.2(a). -/
theorem lemma7_2a {n : ℕ} (hn : n ≠ 0) (h : 13 ≤ leastMissingPrime n) :
    1600 * (leastMissingPrime n + 1) < 7 * psi n :=
  (primorialPsi_bound _ (leastMissingPrime_spec hn).1 h).trans_le
    (Nat.mul_le_mul_left 7 (primorialPsi_le_psi hn))

private theorem leastMissingPrime_le_eleven {n : ℕ} (hn : n ≠ 0)
    (h : ¬13 ≤ leastMissingPrime n) : leastMissingPrime n ≤ 11 := by
  by_contra! h11
  have heq : leastMissingPrime n = 12 := by omega
  have hp := (leastMissingPrime_spec hn).1
  rw [heq] at hp
  exact (by decide : ¬Nat.Prime 12) hp

private theorem large_level_bound {n : ℕ} (h : 2743 ≤ n) :
    1600 * (leastMissingPrime n + 1) < 7 * psi n := by
  have hn : n ≠ 0 := by omega
  by_cases hp : 13 ≤ leastMissingPrime n
  · exact lemma7_2a hn hp
  · have hs := leastMissingPrime_le_eleven hn hp
    have hpsi := le_psi hn
    omega

private def bound (n k : ℕ) : Prop := k * (leastMissingPrime n + 1) < 7 * psi n

private instance (n k : ℕ) : Decidable (bound n k) :=
  inferInstanceAs (Decidable (k * (leastMissingPrime n + 1) < 7 * psi n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem mediumLevelBounds :
    ((List.range' 501 2242).all fun n => decide (bound n 800 ∧ (840 < n → bound n 1600))) =
      true := by decide +kernel

/-- The two inequalities in Lemma 7.2(b). -/
theorem lemma7_2b {n : ℕ} (hn : 500 < n) :
    800 * (leastMissingPrime n + 1) < 7 * psi n ∧
      (840 < n → 1600 * (leastMissingPrime n + 1) < 7 * psi n) := by
  by_cases h : 2743 ≤ n
  · have h1600 := large_level_bound h
    exact ⟨by omega, fun _ => h1600⟩
  · have hm : n ∈ List.range' 501 2242 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    exact of_decide_eq_true ((List.all_eq_true.mp mediumLevelBounds) n hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smallLevelBounds :
    ((List.range' 201 300).all fun n => decide (n ≠ 210 → bound n 400)) = true := by
  decide +kernel

/-- Lemma 7.2(c). -/
theorem lemma7_2c {n : ℕ} (hlo : 200 < n) (hhi : n ≤ 500) (hne : n ≠ 210) :
    400 * (leastMissingPrime n + 1) < 7 * psi n := by
  have hm : n ∈ List.range' 201 300 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  exact of_decide_eq_true ((List.all_eq_true.mp smallLevelBounds) n hm) hne

/-- The levels in Lemma 7.2(b) where the stronger inequality fails. -/
def exceptionalLevels : List ℕ :=
  (List.range' 501 340).filter fun n => decide (¬bound n 1600)

theorem mem_exceptionalLevels_iff (n : ℕ) :
    n ∈ exceptionalLevels ↔ 500 < n ∧ 7 * psi n ≤ 1600 * (leastMissingPrime n + 1) := by
  simp only [exceptionalLevels, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
    bound, not_lt]
  constructor
  · rintro ⟨⟨hlo, _⟩, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hlo, h⟩
    have hhi : n < 501 + 340 := by
      by_contra! hhi
      exact (not_lt_of_ge h) ((lemma7_2b hlo).2 (by omega))
    exact ⟨⟨by omega, hhi⟩, h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem exceptionalLevels_count : exceptionalLevels.length = 105 := by decide +kernel

set_option maxRecDepth 10000 in
theorem exceptionalLevels_nodup : exceptionalLevels.Nodup :=
  (List.nodup_range' (s := 501) (n := 340)).filter _

theorem level210_exception :
    7 * psi 210 ≤ 400 * (leastMissingPrime 210 + 1) := by decide +kernel

/-- The levels listed in Proposition 6.9 as exceptions to the uniform CM-bound check. -/
def exactLevels : List ℕ :=
  [207, 213, 216, 225, 240, 243, 252, 256, 279, 285, 288, 300, 320, 324, 336, 351,
    360, 363, 375, 378, 384, 392, 400, 429, 432, 441, 480, 486, 504, 512, 540, 567,
    576, 600, 640, 648, 675, 720, 756, 768, 784, 800, 864, 900, 972, 1024, 1080,
    1152, 1296, 1440, 1536, 1728, 2304, 2592, 3072, 3456, 4608, 6912]

/-- The levels in Proposition 7.1(b). -/
def indexFourLevels : List ℕ :=
  [216, 225, 256, 288, 320, 384, 432, 512, 576, 648, 675, 768, 864, 1024, 1152,
    1296, 1536, 1728, 2304, 2592, 3456, 4608]

/-- The levels in Proposition 7.1(c), including the arithmetic exceptions of Lemma 7.2(b). -/
def scanX0Levels : List ℕ :=
  (exceptionalLevels.filter fun n => decide (n ∉ indexFourLevels)) ++
    exactLevels.filter fun n => decide (500 < n ∧ n ∉ indexFourLevels ∧ n ∉ exceptionalLevels)

theorem mem_scanX0Levels_iff (n : ℕ) :
    n ∈ scanX0Levels ↔ 500 < n ∧ n ∉ indexFourLevels ∧
      (n ∈ exactLevels ∨ 7 * psi n ≤ 1600 * (leastMissingPrime n + 1)) := by
  simp only [scanX0Levels, List.mem_append, List.mem_filter, decide_eq_true_eq,
    mem_exceptionalLevels_iff]
  tauto

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem scanX0Levels_count : scanX0Levels.length = 113 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem scanX0Levels_nodup : scanX0Levels.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem scanX0Levels_max : scanX0Levels.max? = some 6912 := by decide +kernel

/-- The two gonality estimates in the remark after Lemma 7.2, compared with
(2(\ell+1)) after clearing denominators. -/
def combinedGonalityBound (n : ℕ) : Prop :=
  let ell := leastMissingPrime n
  1600 * (ell + 1) < 7 * psi n ∨ 24 * (ell + 1) * (ell ^ 2 + 1) < psi n * (ell - 1)

instance (n : ℕ) : Decidable (combinedGonalityBound n) := by
  unfold combinedGonalityBound
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem combinedGonalityBound_exceptions :
    scanX0Levels.filter (fun n => decide (¬combinedGonalityBound n)) =
      [510, 540, 570, 600, 630, 840] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem reducedScan_count :
    (scanX0Levels.filter (fun n => decide (¬combinedGonalityBound n ∨ n ∈ exactLevels))).length =
      19 := by decide +kernel

end Paper60.Levels

