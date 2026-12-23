import Paper60.FullScanWork.GenusThreshold
import Paper60.CompactCurve
import Mathlib.Data.Finset.NatDivisors
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-! # The genus of `X₀(n)` and `threshold12`

`twelve_genus : 12 * g(X₀(n)) = 12 + threshold12 n` for every `n ≥ 1` (as integers).
Ingredients (Tau Ceti): the Riemann–Hurwitz count
`12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + [SL₂(ℤ) : Γ₀(n)]`, the closed forms of `ε₂` (`χ₄`) and
`ε₃` (`(·/3)`), `ε∞ = ∑_{g ∣ n} φ(gcd(g, n/g))` and the index formula.  Proved here:
multiplicativity of the cusp sum (`cuspSum_eq`), `index = Levels.psi`, and the matching of the
local factors with those of `threshold12`. -/

namespace Paper60.FullScanWork.Genus69

open Paper60.FullScanSpec CongruenceSubgroup Finset

/-- The cusp count of `X₀(n)`. -/
def cuspSum (n : ℕ) : ℕ := ∑ g ∈ n.divisors, Nat.totient (Nat.gcd g (n / g))

theorem gcd_mul_mul {a1 b1 a2 b2 m n : ℕ} (hmn : m.Coprime n) (ha1 : a1 ∣ m) (hb1 : b1 ∣ m)
    (ha2 : a2 ∣ n) (hb2 : b2 ∣ n) :
    Nat.gcd (a1 * a2) (b1 * b2) = Nat.gcd a1 b1 * Nat.gcd a2 b2 := by
  have hb : b1.Coprime b2 := (hmn.coprime_dvd_left hb1).coprime_dvd_right hb2
  rw [Nat.Coprime.gcd_mul _ hb]
  have h1 : Nat.gcd (a1 * a2) b1 = Nat.gcd a1 b1 :=
    Nat.Coprime.gcd_mul_right_cancel a1 ((hmn.symm.coprime_dvd_left ha2).coprime_dvd_right hb1)
  have h2 : Nat.gcd (a1 * a2) b2 = Nat.gcd a2 b2 := by
    rw [mul_comm]
    exact Nat.Coprime.gcd_mul_right_cancel a2 ((hmn.coprime_dvd_left ha1).coprime_dvd_right hb2)
  rw [h1, h2]

theorem cuspSum_mul {m n : ℕ} (hmn : m.Coprime n) : cuspSum (m * n) = cuspSum m * cuspSum n := by
  unfold cuspSum
  rw [Nat.Coprime.divisors_mul hmn, Finset.sum_map, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_attach (s := m.divisors ×ˢ n.divisors)]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨⟨a, b⟩, hx⟩ := x
  have hx' := hx
  rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx'
  obtain ⟨⟨ha, hm0⟩, hb, hn0⟩ := hx'
  change (Nat.gcd (a * b) (m * n / (a * b))).totient = _
  simp only at ha hb
  have hdiv : m * n / (a * b) = (m / a) * (n / b) := by
    rw [Nat.div_mul_div_comm ha hb]
  rw [hdiv, gcd_mul_mul hmn ha (Nat.div_dvd_of_dvd ha) hb (Nat.div_dvd_of_dvd hb)]
  apply Nat.totient_mul
  exact ((hmn.coprime_dvd_left (Nat.gcd_dvd_left a _ |>.trans ha)).coprime_dvd_right
    (Nat.gcd_dvd_left b _ |>.trans hb))

theorem cuspSum_one : cuspSum 1 = 1 := by decide

theorem cuspSum_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : cuspSum (p ^ e) = cuspsPP p e := by
  unfold cuspSum cuspsPP
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos]
  congr 1
  rcases le_total j (e - j) with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

theorem cuspSum_eq {n : ℕ} (hn : n ≠ 0) :
    cuspSum n = ∏ p ∈ n.primeFactors, cuspsPP p (n.factorization p) := by
  rw [Nat.multiplicative_factorization cuspSum (fun _ _ h => cuspSum_mul h) cuspSum_one hn,
    Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp => cuspSum_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem index_eq {n : ℕ} (hn : n ≠ 0) : (Gamma0 n).index = Levels.psi n := by
  rw [Gamma0_index_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization]
  rfl

theorem chi4_term {p : ℕ} (hp : p.Prime) :
    (1 + ZMod.χ₄ p : ℤ) = ((if p = 2 then 1 else if p % 4 = 1 then 2 else 0 : ℕ) : ℤ) := by
  by_cases h2 : p = 2
  · subst h2; simp only [ite_true]; decide
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · rw [ZMod.χ₄_nat_one_mod_four h4]; simp [h2, h4]
    · rw [ZMod.χ₄_nat_three_mod_four h4]; simp [h2, h4]

theorem leg3_zero : legendreSym 3 0 = 0 := by decide
theorem leg3_one : legendreSym 3 1 = 1 := by decide
theorem leg3_two : legendreSym 3 2 = -1 := by decide

theorem leg3_term {p : ℕ} (hp : p.Prime) :
    (1 + legendreSym 3 p : ℤ) = ((if p = 3 then 1 else if p % 3 = 1 then 2 else 0 : ℕ) : ℤ) := by
  rw [legendreSym.mod 3 (p : ℤ)]
  have hc : ((p : ℤ) % ((3 : ℕ) : ℤ)) = ((p % 3 : ℕ) : ℤ) := by push_cast; omega
  rw [hc]
  by_cases h3 : p = 3
  · subst h3; simp
  · have h : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h0 => h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    rcases h with h | h <;> rw [h]
    · simp [h3]
    · simp [h3, leg3_two]

theorem nu2_eq (n : ℕ) :
    (Nat.card {x : ZMod n // x ^ 2 + 1 = 0} : ℤ) =
      ((if 4 ∣ n then 0 else ∏ p ∈ n.primeFactors,
        if p = 2 then 1 else if p % 4 = 1 then 2 else 0 : ℕ) : ℤ) := by
  rw [TauCeti.ZMod.natCard_sq_add_one_eq_zero]
  split_ifs
  · rfl
  · push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [chi4_term (Nat.prime_of_mem_primeFactors hp)]; push_cast; rfl

theorem nu3_eq (n : ℕ) :
    (Nat.card {x : ZMod n // x ^ 2 - x + 1 = 0} : ℤ) =
      ((if 9 ∣ n then 0 else ∏ p ∈ n.primeFactors,
        if p = 3 then 1 else if p % 3 = 1 then 2 else 0 : ℕ) : ℤ) := by
  rw [TauCeti.ZMod.natCard_sq_sub_self_add_one_eq_zero]
  split_ifs
  · rfl
  · push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [leg3_term (Nat.prime_of_mem_primeFactors hp)]; push_cast; rfl

/-- **Genus of `X₀(n)`**: `12 g = 12 + threshold12 n`. -/
theorem twelve_genus (n : ℕ) [NeZero n] :
    12 * (Analytic.genus (Gamma0 n) : ℤ) = 12 + threshold12 n := by
  have hn : n ≠ 0 := NeZero.ne n
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add n
  have h' : (12 * (Analytic.genus (Gamma0 n) : ℤ)) +
      3 * (Nat.card {x : ZMod n // x ^ 2 + 1 = 0} : ℤ) +
      4 * (Nat.card {x : ZMod n // x ^ 2 - x + 1 = 0} : ℤ) + 6 * (cuspSum n : ℤ) =
      12 + ((Gamma0 n).index : ℤ) := by exact_mod_cast h
  rw [nu2_eq, nu3_eq, index_eq hn, cuspSum_eq hn] at h'
  unfold threshold12
  push_cast at h' ⊢
  linarith

end Paper60.FullScanWork.Genus69
