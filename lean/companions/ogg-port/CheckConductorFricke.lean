import CheckConductorFrickeSource
import CheckConductorOldFricke
import CheckConductorLocalize

/-! # Lemma 3.1(b) for arbitrary weight-two newforms

At a prime where the twisting conductor exceeds the level's prime part,
we compute the first coefficient after Fricke in two ways. The Gauss sum
calculation gives a nonzero coefficient, and a coefficient of absolute value
one at a good prime. If the primitive twist level were also too small, the
top degeneracy term of the depleted oldform would contradict this.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Conductor

open TauCeti HeckeRing.GL2 Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups TauCeti.ExactDivisor

noncomputable section

variable {N m q r : ℕ} [NeZero N] [NeZero m]

/-- At the common level the coefficientwise twist is a depleted oldform
of its primitive associate. -/
private theorem old_twist_bound {L t : ℕ} [NeZero L] (f : Newform N 2)
    (ψ : DirichletCharacter ℂ m) (hq : q.Prime) (hqM : q ∣ m) (ht : 2 ≤ t)
    (hNm : N * m ∣ L) (hmm : m * m ∣ L) (hL : f.primitiveTwistLevel ψ * q ^ t = L) :
    let F := CuspForm.twist ψ hNm hmm f.toCuspForm
    let z := (qExpansion 1 (frickeOperatorCusp 2 F)).coeff 1
    ‖z‖ < 1 ∧ (2 < t → z = 0) := by
  intro F z
  have hfspace := f.mem_charSpace
  have hNL : N ∣ L := dvd_of_mul_right_dvd hNm
  have hmL : m ∣ L := dvd_of_mul_left_dvd hmm
  have hTL := f.primitiveTwistLevel_dvd ψ hNm hmm
  refine fricke_coeff_one_old (f.primitiveTwist ψ) hL hq ht rfl F ?_ ?_ ?_ ?_
  · rw [f.primitiveTwist_χ_comp_unitsMap ψ hTL hNL hmL]
    exact CuspForm.twist_mem_cuspFormCharSpace ψ hNm hmm hfspace
  · intro p hp hpL
    have hpN := hpL.coprime_dvd_right hNL
    have hpm := hpL.coprime_dvd_right hmL
    dsimp only [F]
    rw [CuspForm.heckeTCuspNat_twist_eq_smul ψ hNm hmm hfspace hp hpL
        (f.heckeTCuspNat_eq_eigenvalue_smul hp hpN),
      ← f.qExpansion_coeff_eq_eigenvalue ⟨p,hp.pos⟩ hpN,
      ← (f.primitiveTwist ψ).qExpansion_coeff_eq_eigenvalue ⟨p,hp.pos⟩
        (hpL.coprime_dvd_right hTL)]
    exact congrArg (fun c : ℂ ↦ c • F) (f.qExpansion_coeff_primitiveTwist ψ hp hpN hpm).symm
  · dsimp only [F]
    rw [CuspForm.qExpansion_twist_coeff, Nat.cast_one, map_one, f.qExpansion_coeff_one, one_mul]
  · intro d hd hd1
    have hqd : q ∣ d := by
      obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
      exact dvd_pow_self q (by intro h; simp [h] at hd1)
    have hnd : ¬ IsUnit (d : ZMod m) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h ↦ Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqd, hqM⟩ h
    dsimp only [F]
    rw [CuspForm.qExpansion_twist_coeff, MulChar.map_nonunit ψ hnd, zero_mul]

/-- The factor away from the twisting prime divides the primitive twist level.
If the latter is also missing the prime power, the index in the common level
has exponent at least two, with equality only at conductor exponent one. -/
private theorem exists_twist_index {Q : ℕ} (f : Newform N 2)
    (ψ : DirichletCharacter ℂ m) (hq : q.Prime) (hm : m = q ^ r)
    (hQ : Q ∥ N) (hQm : Q.Coprime m) (hN : N ∣ Q * m)
    (hT : ¬ m ∣ f.primitiveTwistLevel ψ) :
    ∃ t, r < t ∧ f.primitiveTwistLevel ψ * q ^ t = Q * m * m := by
  have hQT : Q ∣ f.primitiveTwistLevel ψ := by
    refine dvd_of_dvd_twistLevel_of_coprime (f.primitiveTwist ψ) ψ⁻¹ hQm ?_
    rw [f.primitiveTwistLevel_primitiveTwist_inv]
    exact hQ.dvd
  have hTL := f.primitiveTwistLevel_dvd ψ (Nat.mul_dvd_mul_right hN m)
    (show m * m ∣ Q * m * m from ⟨Q, by ring⟩)
  obtain ⟨s, hs⟩ := hQT
  have hsd : s ∣ q ^ (r + r) := by
    apply Nat.dvd_of_mul_dvd_mul_left hQ.pos
    rwa [pow_add, ← hm, ← mul_assoc, ← hs]
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hsd
  have hjr : j < r := by
    by_contra! h
    exact hT (by rw [hs, hm, hj]; exact (pow_dvd_pow q h).trans (dvd_mul_left _ _))
  refine ⟨r + r - j, by omega, ?_⟩
  rw [hs, hj, mul_assoc, ← pow_add, show j + (r + r - j) = r + r by omega, pow_add, ← hm,
    mul_assoc]

/-- Lemma 3.1(b) for a primitive character of prime-power conductor
which does not divide the source level. -/
theorem primePower_dvd_primitiveTwistLevel (f : Newform N 2)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hq : q.Prime)
    (hr : 0 < r) (hm : m = q ^ r) (hn : ¬ m ∣ N) : m ∣ f.primitiveTwistLevel ψ := by
  by_contra hT
  let Q := N / q ^ N.factorization q
  have hQ : Q ∥ N := TauCeti.Nat.isExactDivisor_primePow.div (NeZero.ne N)
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hQm : Q.Coprime m := by
    rw [hm]
    exact (Nat.coprime_ordCompl hq (NeZero.ne N)).symm.pow_right _
  have hi : N.factorization q < r := by
    by_contra! h
    exact hn (hm ▸ (hq.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr h)
  have he : Q * q ^ N.factorization q = N := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self N q
  have hdiv : N / Q = q ^ N.factorization q := by
    exact (congrArg (· / Q) he.symm).trans (Nat.mul_div_cancel_left _ hQ.pos)
  have hs : N / Q ∣ m := by rw [hdiv, hm]; exact pow_dvd_pow q hi.le
  have hne : N / Q ≠ m := by
    intro h
    exact hn (h ▸ Nat.div_dvd_of_dvd hQ.dvd)
  have hN : N ∣ Q * m := (Nat.mul_div_cancel' hQ.dvd).symm.dvd.trans
    (Nat.mul_dvd_mul_left Q hs)
  obtain ⟨t, hrt, hL⟩ := exists_twist_index f ψ hq hm hQ hQm hN hT
  obtain ⟨hz, hzn⟩ := fricke_coeff_one_twist f ψ hψ hq hm hQ hQm hs hne hN
  obtain ⟨hlt, hzero⟩ := old_twist_bound f ψ hq (hm ▸ dvd_pow_self q hr.ne') (by omega)
    (Nat.mul_dvd_mul_right hN m) ⟨Q, by ring⟩ hL
  by_cases ht : 2 < t
  · exact hz (hzero ht)
  · have hQeq : Q = N := by
      simpa only [show N.factorization q = 0 by omega, pow_zero, mul_one] using he
    exact hlt.ne (hzn hQeq)

theorem primePowerBound : PrimePowerBound :=
  fun f ψ hψ hq hr hm hn ↦ primePower_dvd_primitiveTwistLevel f ψ hψ hq hr hm hn

/-- Paper 60, Lemma 3.1(b). Every common multiple of the two newform
levels is divisible by the conductor of the twisting character. -/
theorem conductor_dvd {B : ℕ} (f : Newform N 2) (ψ : DirichletCharacter ℂ m)
    (hN : N ∣ B) (hT : f.primitiveTwistLevel ψ ∣ B) : ψ.conductor ∣ B :=
  conductor_dvd_of_primePowerBound primePowerBound f ψ hN hT

#print axioms primePower_dvd_primitiveTwistLevel
#print axioms primePowerBound
#print axioms conductor_dvd

end
end Paper60.OggPort.Conductor
