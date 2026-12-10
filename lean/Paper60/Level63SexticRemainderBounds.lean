import Paper60.Level63SexticPacked
import Paper60.Level63SexticOcticData
import Paper60.Level63SexticBoundLanguage

/-! A checked bound on monic octic reduction for signed monomial lists. -/

namespace Paper60.Level63.QuotientPencil.Tower

open Polynomial
open scoped Polynomial BigOperators

private def shiftDigits (a : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![-a 7, a 0 + 3*a 7, a 1 - 4*a 7, a 2 + 3*a 7,
    a 3 - 3*a 7, a 4 + 3*a 7, a 5 - 4*a 7, a 6 + 3*a 7]

private theorem digits_init (k : Fin 8) : octicDigits 0 k = if k = 0 then 1 else 0 := by
  have h : ∀ k : Fin 8, octicDigits 0 k = if k = 0 then 1 else 0 := by decide +kernel
  exact h k

private theorem digits_step (n : Fin 42) :
    octicDigits n.succ = shiftDigits (octicDigits n.castSucc) := by
  have h : ∀ (n : Fin 42) (k : Fin 8),
      octicDigits n.succ k = shiftDigits (octicDigits n.castSucc) k := by decide +kernel
  exact funext (h n)

private theorem digits_height (n : Fin 43) (k : Fin 8) :
    (octicDigits n k).natAbs ≤ 10^8 := by
  have h : ∀ (n : Fin 43) (k : Fin 8), (octicDigits n k).natAbs ≤ 10^8 := by decide +kernel
  exact h n k

private noncomputable def digitPolynomial (a : Fin 8 → ℤ) : ℤ[X] :=
  ∑ r : Fin 8, Polynomial.C (a r) * Polynomial.X ^ r.val

private theorem digitPolynomial_degree (a : Fin 8 → ℤ) :
    (digitPolynomial a).natDegree ≤ 7 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))

private theorem digitPolynomial_shift (a : Fin 8 → ℤ) :
    digitPolynomial (shiftDigits a) = Polynomial.X * digitPolynomial a - Polynomial.C (a 7) * octic := by
  simp [digitPolynomial, shiftDigits, octic, Fin.sum_univ_succ]
  ring

private theorem digitPolynomial_coeff (a : Fin 8 → ℤ) (k : ℕ) :
    (digitPolynomial a).coeff k = if hk : k < 8 then a ⟨k,hk⟩ else 0 := by
  unfold digitPolynomial
  change (lcoeff ℤ k) (∑ r : Fin 8, C (a r) * X^r.val) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨k,h⟩ : Fin 8)]
    · simp
    · intro i _ hi
      have hne : ¬i.val = k := fun he ↦ hi (Fin.ext he)
      simp [Ne.symm hne]
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)

private theorem pow_dvd_sub_digits (n : ℕ) (hn : n < 43) :
    octic ∣ (Polynomial.X : ℤ[X]) ^ n - digitPolynomial (octicDigits ⟨n,hn⟩) := by
  induction n with
  | zero =>
    have h : octicDigits 0 = fun k ↦ if k = 0 then 1 else 0 := funext digits_init
    simp [h, digitPolynomial, ite_mul]
  | succ n ih =>
    let m : Fin 42 := ⟨n, by omega⟩
    change octic ∣ Polynomial.X ^ (n + 1) - digitPolynomial (octicDigits m.succ)
    rw [digits_step, digitPolynomial_shift, pow_succ']
    have h : octic ∣ (Polynomial.X : ℤ[X]) ^ n -
        digitPolynomial (octicDigits m.castSucc) := ih (by omega)
    convert dvd_add (dvd_mul_of_dvd_right h Polynomial.X)
      (dvd_mul_left octic (Polynomial.C (octicDigits m.castSucc 7))) using 1
    ring

private theorem modByMonic_pow_digits (n : ℕ) (hn : n < 43) :
    (Polynomial.X : ℤ[X]) ^ n %ₘ octic = digitPolynomial (octicDigits ⟨n,hn⟩) := by
  rw [modByMonic_eq_of_dvd_sub octic_monic (pow_dvd_sub_digits n hn)]
  apply (modByMonic_eq_self_iff octic_monic).mpr
  have h : (digitPolynomial (octicDigits ⟨n,hn⟩)).degree ≤ (7 : WithBot ℕ) :=
    degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (digitPolynomial_degree _))
  rw [degree_eq_natDegree octic_monic.ne_zero, octic_natDegree]
  exact h.trans_lt (by decide)

abbrev SignedMonomial := ℕ × ℕ × ℤ

/-- A signed term in the two variables, with the exponent of the root second. -/
noncomputable def signedMonomial (m : SignedMonomial) : ℤ[X][X] :=
  C (C m.2.2 * Polynomial.X ^ m.1) * Polynomial.X ^ m.2.1

private theorem monomial_remainder (a z : ℕ) (c : ℤ) (hz : z < 43) :
    signedMonomial (a,z,c) %ₘ octicZ =
      C (C c * Polynomial.X ^ a) * (digitPolynomial (octicDigits ⟨z,hz⟩)).map Polynomial.C := by
  let d := digitPolynomial (octicDigits ⟨z,hz⟩)
  let D := d.map (Polynomial.C : ℤ →+* ℤ[X])
  let F : ℤ[X][X] := C (C c * Polynomial.X ^ a)
  have he : (Polynomial.X : ℤ[X][X]) ^ z %ₘ octicZ = D := by
    have h := congrArg (Polynomial.map (Polynomial.C : ℤ →+* ℤ[X])) (modByMonic_pow_digits z hz)
    simpa [octicZ, D, d, Polynomial.map_modByMonic _ octic_monic, Polynomial.map_pow, Polynomial.map_X] using h
  have hf : octicZ ∣ (Polynomial.X : ℤ[X][X]) ^ z - D := by
    rw [← he]
    exact dvd_neg.mp (by simpa only [neg_sub] using
      (dvd_modByMonic_sub ((Polynomial.X : ℤ[X][X]) ^ z) octicZ))
  change (F * Polynomial.X ^ z) %ₘ octicZ = F * D
  rw [modByMonic_eq_of_dvd_sub octicZ_monic (by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hf F : octicZ ∣ F * Polynomial.X ^ z - F*D)]
  apply (modByMonic_eq_self_iff octicZ_monic).mpr
  have hD : D.natDegree ≤ 7 := natDegree_map_le.trans (digitPolynomial_degree _)
  have hFD : (F * D).natDegree ≤ 7 := (natDegree_C_mul_le _ _).trans hD
  rw [degree_eq_natDegree octicZ_monic.ne_zero, octicZ_natDegree]
  exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hFD)).trans_lt (by decide)

private theorem monomial_bounds (m : SignedMonomial) (ha : m.1 ≤ 75) (hz : m.2.1 ≤ 42)
    (k : ℕ) : ((signedMonomial m %ₘ octicZ).coeff k).natDegree ≤ 75 ∧
      ∀ n : ℕ, (((signedMonomial m %ₘ octicZ).coeff k).coeff n).natAbs ≤ m.2.2.natAbs * 10^8 := by
  obtain ⟨a,z,c⟩ := m
  change a ≤ 75 at ha
  change z ≤ 42 at hz
  rw [monomial_remainder a z c (by omega), coeff_C_mul, coeff_map, digitPolynomial_coeff]
  split
  · rename_i hk
    constructor
    · have h₁ : (C c * X^a : ℤ[X]).natDegree ≤ a :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
      have h₂ : (C (octicDigits ⟨z, by omega⟩ ⟨k,hk⟩)).natDegree ≤ 0 := by simp
      exact (natDegree_mul_le.trans (add_le_add h₁ h₂)).trans (by simpa using ha)
    · intro n
      rw [coeff_mul_C, coeff_C_mul, coeff_X_pow, Int.natAbs_mul, Int.natAbs_mul]
      by_cases h : n = a
      · simpa [h] using Nat.mul_le_mul_left c.natAbs (digits_height ⟨z, by omega⟩ ⟨k,hk⟩)
      · simp [h]
  · simp

private theorem list_remainder_bounds (m : List SignedMonomial)
    (hm : ∀ t ∈ m, t.1 ≤ 75 ∧ t.2.1 ≤ 42) (k : ℕ) :
    (((m.map signedMonomial).sum %ₘ octicZ).coeff k).natDegree ≤ 75 ∧
      ∀ n : ℕ, ((((m.map signedMonomial).sum %ₘ octicZ).coeff k).coeff n).natAbs ≤
        (m.map (fun x ↦ x.2.2.natAbs)).sum * 10^8 := by
  induction m with
  | nil => simp
  | cons u us ih =>
    have hu := hm u (by simp)
    have hl := monomial_bounds u hu.1 hu.2 k
    have hr := ih (fun v hv ↦ hm v (by simp [hv]))
    simp only [List.map_cons, List.sum_cons, add_modByMonic, coeff_add, add_mul]
    exact ⟨natDegree_add_le_of_degree_le hl.1 hr.1, fun n ↦
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hl.2 n) (hr.2 n))⟩

/-- A signed monomial list with bounded degree and total coefficient mass
supplies the two bounds needed by the packed decoder. -/
theorem remainderBounds_of_monomial_list {p : ℤ[X][X]} (m : List SignedMonomial)
    (hp : (m.map signedMonomial).sum = p)
    (hm : ∀ t ∈ m, t.1 ≤ 75 ∧ t.2.1 ≤ 42)
    (hh : (m.map (fun x ↦ x.2.2.natAbs)).sum ≤ 10^150) :
    RemainderBounds (p %ₘ octicZ) := by
  intro k
  have h := list_remainder_bounds m hm k
  rw [hp] at h
  exact ⟨h.1, fun n ↦ ((h.2 n).trans (Nat.mul_le_mul_right _ hh)).trans_lt (by decide +kernel)⟩

/-- Convert a degree and mass certificate to the packed remainder bounds. -/
theorem remainderBounds_of_rawMonomialBounds {p : ℤ[X][X]} (hp : RawMonomialBounds p) :
    RemainderBounds (p %ₘ octicZ) := by
  obtain ⟨ts, he, ht, hm⟩ := hp
  exact remainderBounds_of_monomial_list ts he ht hm

end Paper60.Level63.QuotientPencil.Tower
