import Mathlib

/-! Products of two relatively prime ideal powers, including the case where a factor is the
unit ideal. The exponent pairs describe the entire divisor lattice when each factor is prime or
the unit ideal. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open Ideal
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The ideal with exponents `x` at the two given factors. -/
def twoPrimePowers (P Q : Ideal (𝓞 K)) (x : ℕ × ℕ) : Ideal (𝓞 K) :=
  P ^ x.1 * Q ^ x.2

omit [NumberField K] in
@[simp]
theorem twoPrimePowers_one_right (P : Ideal (𝓞 K)) (x : ℕ × ℕ) :
    twoPrimePowers P 1 x = P ^ x.1 := by simp only [twoPrimePowers, one_pow, mul_one]

omit [NumberField K] in
@[simp]
theorem twoPrimePowers_one_left (Q : Ideal (𝓞 K)) (x : ℕ × ℕ) :
    twoPrimePowers 1 Q x = Q ^ x.2 := by simp only [twoPrimePowers, one_pow, one_mul]

private theorem pow_max_eq_inf {R : Type*} [CommRing R] (I : Ideal R) (a b : ℕ) :
    I ^ max a b = I ^ a ⊓ I ^ b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, inf_eq_right.mpr (Ideal.pow_le_pow_right h)]
  · rw [max_eq_left h, inf_eq_left.mpr (Ideal.pow_le_pow_right h)]

omit [NumberField K] in
/-- Coordinatewise maximum becomes intersection of ideals. -/
theorem twoPrimePowers_sup (P Q : Ideal (𝓞 K)) (hcop : P ⊔ Q = ⊤) (x y : ℕ × ℕ) :
    twoPrimePowers P Q (x ⊔ y) = twoPrimePowers P Q x ⊓ twoPrimePowers P Q y := by
  have hprod (z : ℕ × ℕ) : twoPrimePowers P Q z = P ^ z.1 ⊓ Q ^ z.2 :=
    Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hcop))
  rw [hprod, hprod, hprod]
  change P ^ max x.1 y.1 ⊓ Q ^ max x.2 y.2 = (P ^ x.1 ⊓ Q ^ x.2) ⊓ (P ^ y.1 ⊓ Q ^ y.2)
  rw [pow_max_eq_inf, pow_max_eq_inf]
  ac_rfl

/-- Coordinatewise minimum becomes the sum of ideals. -/
theorem twoPrimePowers_inf (P Q : Ideal (𝓞 K)) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hcop : P ⊔ Q = ⊤) (x y : ℕ × ℕ) :
    twoPrimePowers P Q (x ⊓ y) = twoPrimePowers P Q x ⊔ twoPrimePowers P Q y := by
  have hne : twoPrimePowers P Q (x ⊔ y) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hQ0)
  apply mul_right_cancel₀ hne
  calc
    twoPrimePowers P Q (x ⊓ y) * twoPrimePowers P Q (x ⊔ y) =
        twoPrimePowers P Q x * twoPrimePowers P Q y := by
      change (P ^ min x.1 y.1 * Q ^ min x.2 y.2) * (P ^ max x.1 y.1 * Q ^ max x.2 y.2) =
        (P ^ x.1 * Q ^ x.2) * (P ^ y.1 * Q ^ y.2)
      have h₁ : min x.1 y.1 + max x.1 y.1 = x.1 + y.1 := by omega
      have h₂ : min x.2 y.2 + max x.2 y.2 = x.2 + y.2 := by omega
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, h₁, h₂, pow_add, pow_add, mul_mul_mul_comm]
    _ = (twoPrimePowers P Q x ⊔ twoPrimePowers P Q y) * twoPrimePowers P Q (x ⊔ y) := by
      rw [twoPrimePowers_sup P Q hcop, Ideal.sup_mul_inf]

private theorem exists_pow_le_of_dvd_prime_or_one {P g : Ideal (𝓞 K)}
    (hP : P.IsPrime ∨ P = 1) (hP0 : P ≠ 0) {n : ℕ} (hg : g ∣ P ^ n) :
    ∃ a ≤ n, g = P ^ a ∧ (P = 1 → a = 0) := by
  rcases hP with hP | rfl
  · have hp := Ideal.prime_of_isPrime (show P ≠ ⊥ from hP0) hP
    obtain ⟨a, ha, hassoc⟩ := (dvd_prime_pow hp n).mp hg
    exact ⟨a, ha, associated_iff_eq.mp hassoc, fun h => (hp.not_isUnit (h ▸ isUnit_one)).elim⟩
  · have hg1 : g ∣ 1 := by simpa only [one_pow] using hg
    refine ⟨0, Nat.zero_le _, ?_, fun _ => rfl⟩
    rw [pow_zero]
    exact dvd_antisymm hg1 (one_dvd _)

/-- A divisor of a product of the two prime powers has a pair of bounded exponents. The exponent
for any unit factor can be chosen to be zero. -/
theorem exists_twoPrimePowers_of_dvd_normalized (P Q : Ideal (𝓞 K))
    (hP : P.IsPrime ∨ P = 1) (hQ : Q.IsPrime ∨ Q = 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) {x : ℕ × ℕ} {g : Ideal (𝓞 K)}
    (hg : g ∣ twoPrimePowers P Q x) :
    ∃ y ≤ x, g = twoPrimePowers P Q y ∧
      (P = 1 → y.1 = 0) ∧ (Q = 1 → y.2 = 0) := by
  obtain ⟨gP, gQ, hgP, hgQ, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hg
  obtain ⟨a, ha, rfl, ha0⟩ := exists_pow_le_of_dvd_prime_or_one hP hP0 hgP
  obtain ⟨b, hb, rfl, hb0⟩ := exists_pow_le_of_dvd_prime_or_one hQ hQ0 hgQ
  exact ⟨(a, b), ⟨ha, hb⟩, rfl, ha0, hb0⟩

/-- Every divisor is represented by a coordinatewise smaller exponent pair. -/
theorem exists_twoPrimePowers_of_dvd (P Q : Ideal (𝓞 K))
    (hP : P.IsPrime ∨ P = 1) (hQ : Q.IsPrime ∨ Q = 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) {x : ℕ × ℕ} {g : Ideal (𝓞 K)}
    (hg : g ∣ twoPrimePowers P Q x) :
    ∃ y ≤ x, g = twoPrimePowers P Q y := by
  obtain ⟨y, hy, hg, -, -⟩ := exists_twoPrimePowers_of_dvd_normalized P Q hP hQ hP0 hQ0 hg
  exact ⟨y, hy, hg⟩

private theorem first_exponent_le_of_dvd {P Q : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hP0 : P ≠ 0) (hcop : P ⊔ Q = ⊤) {x y : ℕ × ℕ}
    (h : twoPrimePowers P Q x ∣ twoPrimePowers P Q y) : x.1 ≤ y.1 := by
  have hp := Ideal.prime_of_isPrime (show P ≠ ⊥ from hP0) hP
  have hdiv : P ^ x.1 ∣ P ^ y.1 * Q ^ y.2 := (dvd_mul_right _ _).trans h
  have hgcd : gcd (P ^ x.1) (Q ^ y.2) = 1 := by
    rw [Ideal.gcd_eq_sup, Ideal.one_eq_top]
    exact Ideal.pow_sup_pow_eq_top hcop
  have hcancel := dvd_mul_gcd_iff_dvd_mul.mpr hdiv
  rw [hgcd, mul_one] at hcancel
  exact (pow_dvd_pow_iff hP0 hp.not_isUnit).mp hcancel

/-- For distinct nonzero prime ideals, the exponents are unique. If `Q = 1`, uniqueness holds
when its exponent is taken to be zero. -/
theorem twoPrimePowers_injective (P Q : Ideal (𝓞 K))
    (hP : P.IsPrime) (hQ : Q.IsPrime ∨ Q = 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hcop : P ⊔ Q = ⊤) :
    Set.InjOn (twoPrimePowers P Q) {x | Q = 1 → x.2 = 0} := by
  intro x hx y hy hxy
  change (Q = 1 → x.2 = 0) at hx
  change (Q = 1 → y.2 = 0) at hy
  have hforward : twoPrimePowers P Q x ∣ twoPrimePowers P Q y := by rw [hxy]
  have hback : twoPrimePowers P Q y ∣ twoPrimePowers P Q x := by rw [hxy]
  have hfst := le_antisymm (first_exponent_le_of_dvd hP hP0 hcop hforward)
    (first_exponent_le_of_dvd hP hP0 hcop hback)
  apply Prod.ext hfst
  rcases hQ with hQ | hQ
  · have hcop' : Q ⊔ P = ⊤ := by rwa [sup_comm]
    have hforward' : twoPrimePowers Q P x.swap ∣ twoPrimePowers Q P y.swap := by
      simpa only [twoPrimePowers, Prod.fst_swap, Prod.snd_swap, mul_comm] using hforward
    have hback' : twoPrimePowers Q P y.swap ∣ twoPrimePowers Q P x.swap := by
      simpa only [twoPrimePowers, Prod.fst_swap, Prod.snd_swap, mul_comm] using hback
    exact le_antisymm (first_exponent_le_of_dvd hQ hQ0 hcop' hforward')
      (first_exponent_le_of_dvd hQ hQ0 hcop' hback')
  · exact (hx hQ).trans (hy hQ).symm

/-- With one prime factor and the unit ideal, the first exponent determines the ideal. -/
theorem twoPrimePowers_one_right_injective (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hP0 : P ≠ 0) : Function.Injective (fun n : ℕ => twoPrimePowers P 1 (n, 0)) := by
  intro a b h
  have hi := twoPrimePowers_injective P 1 hP (Or.inr rfl) hP0 one_ne_zero
    (by rw [Ideal.one_eq_top, sup_top_eq])
  exact congrArg Prod.fst (hi (x₁ := (a, 0)) (x₂ := (b, 0)) (fun _ => rfl) (fun _ => rfl) h)

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_sup
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_inf
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_twoPrimePowers_of_dvd_normalized
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_twoPrimePowers_of_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_injective
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_one_right_injective
