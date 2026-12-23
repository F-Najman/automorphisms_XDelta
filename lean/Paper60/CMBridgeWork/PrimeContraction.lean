import Mathlib

/-! # Contraction of a prime power to the rational integers -/

namespace Paper60.CMBridgeWork.IdealCharacters

open Ideal
open scoped NumberField

/-- At a prime above `p` with ramification index `e`, membership in `P ^ a` for a
rational integer is divisibility by `p` to the ceiling of `a / e`. -/
theorem intCast_mem_prime_pow_iff {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) {p e : ℕ} (hp : p.Prime)
    (Q : Ideal (𝓞 K)) (he : 0 < e) (hPQ : IsCoprime P Q)
    (hfactor : Ideal.span {(p : 𝓞 K)} = P ^ e * Q) (a : ℕ) (z : ℤ) :
    (z : 𝓞 K) ∈ P ^ a ↔ ((p ^ ((a + e - 1) / e) : ℕ) : ℤ) ∣ z := by
  by_cases hz : z = 0
  · subst z
    simp
  let v : Ideal ℤ := Ideal.span {(p : ℤ)}
  let J : Ideal ℤ := Ideal.span {z}
  have hv0 : v ≠ ⊥ := by simpa [v] using hp.ne_zero
  have hJ0 : J ≠ ⊥ := by simpa [J] using hz
  have hvp : v.IsPrime := (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  have hvMap : v.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [v, Ideal.map_span]
  have hJMap : J.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(z : 𝓞 K)} := by
    simp [J, Ideal.map_span]
  have hle : v ≤ P.comap (algebraMap ℤ (𝓞 K)) := by
    rw [← Ideal.map_le_iff_le_comap, hvMap, hfactor]
    exact Ideal.mul_le_left.trans (Ideal.pow_le_self he.ne')
  have hOver : P.LiesOver v := by
    refine ⟨?_⟩
    exact (hvp.isMaximal hv0).eq_of_le (hP.comap _).ne_top hle
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hvprime : Prime v := Ideal.prime_of_isPrime hv0 hvp
  have hndvd : ¬ P ∣ Q := by
    intro h
    have hb := Ideal.isCoprime_iff_sup_eq.mp hPQ
    rw [sup_eq_left.mpr (Ideal.dvd_iff_le.mp h)] at hb
    exact hP.ne_top hb
  have hmult : emultiplicity P (v.map (algebraMap ℤ (𝓞 K))) = (e : ℕ∞) := by
    rw [hvMap, hfactor, emultiplicity_mul hPprime, emultiplicity_pow_self_of_prime hPprime,
      emultiplicity_eq_zero.mpr hndvd, add_zero]
  have hram : v.ramificationIdx' P = e := by
    rw [Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity
      (Ideal.map_ne_bot_of_ne_bot hv0) hP]
    exact congrArg ENat.toNat hmult
  have hf : FiniteMultiplicity v J := FiniteMultiplicity.of_prime_left hvprime hJ0
  have hTransport := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    hJ0 hvprime.irreducible hPprime.irreducible hP0
  have hL : (z : 𝓞 K) ∈ P ^ a ↔ a ≤ e * multiplicity v J := by
    rw [← Ideal.dvd_span_singleton, ← hJMap, pow_dvd_iff_le_emultiplicity, hTransport, hram,
      hf.emultiplicity_eq_multiplicity, ← Nat.cast_mul, ENat.natCast_le_natCast]
  have hR (b : ℕ) : ((p ^ b : ℕ) : ℤ) ∣ z ↔ b ≤ multiplicity v J := by
    rw [← hf.pow_dvd_iff_le_multiplicity, Nat.cast_pow]
    change (p : ℤ) ^ b ∣ z ↔ Ideal.span {(p : ℤ)} ^ b ∣ Ideal.span {z}
    rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
  rw [hL, hR, ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul he]

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.intCast_mem_prime_pow_iff
