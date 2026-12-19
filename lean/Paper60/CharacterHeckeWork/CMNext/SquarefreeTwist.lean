import Paper60.CharacterHeckeWork.CMNext.OldformFricke
import Paper60.CharacterHeckeWork.CMNext.TwistFricke
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

/-! A squarefree-level weight-two newform of trivial character has no nontrivial
quadratic self-twist. -/

namespace Paper60.CharacterHeckeWork.CMNext

open UpperHalfPlane HeckeRing.GL2 TauCeti CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped MatrixGroups TauCeti.ExactDivisor

noncomputable section

/-- At squarefree level a nontrivial primitive quadratic twist must change some
Hecke eigenvalue at a prime away from both the level and the twisting modulus. -/
theorem not_forall_good_prime_eq_quadratic_twist {N m : ℕ} [NeZero N] [NeZero m]
    (f : Newform N 2) (hχ : f.χ = 1) (hN : Squarefree N) (hm : 1 < m)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1)
    (hfix : ∀ (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N), p.Coprime m →
      ψ (p : ZMod m) * f.eigenvalue ⟨p, hp.pos⟩ hpN = f.eigenvalue ⟨p, hp.pos⟩ hpN) :
    False := by
  let s := N.gcd m
  let Q := N / s
  let T := m / s
  let R := m * T
  have hsN : s ∣ N := Nat.gcd_dvd_left N m
  have hsm : s ∣ m := Nat.gcd_dvd_right N m
  have hQs : Q * s = N := Nat.div_mul_cancel hsN
  have hTs : T * s = m := Nat.div_mul_cancel hsm
  have hQm : Q.Coprime m := by
    by_contra hn
    obtain ⟨p, hp, hpQ, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hps : p ∣ s := Nat.dvd_gcd (hpQ.trans (Nat.div_dvd_of_dvd hsN)) hpm
    exact Nat.squarefree_iff_prime_squarefree.mp hN p hp
      (hQs ▸ Nat.mul_dvd_mul hpQ hps)
  have hQ : Q ∥ N := by
    refine ⟨⟨s, hQs.symm⟩, ?_⟩
    rw [show N / Q = s by rw [← hQs, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hQs ▸ NeZero.ne N)))]]
    exact hQm.coprime_dvd_right hsm
  have hNQm : N ∣ Q * m := hQs ▸ Nat.mul_dvd_mul_left Q hsm
  have hR0 : R ≠ 0 := mul_ne_zero (NeZero.ne m) (left_ne_zero_of_mul (hTs ▸ NeZero.ne m))
  have hR : 1 < R := hm.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hR0) (dvd_mul_right m T))
  have hRm : R ∣ m * m := Nat.mul_dvd_mul_left m (Nat.div_dvd_of_dvd hsm)
  have hL : N * R = twistLevel Q m := by
    dsimp [R, twistLevel]
    calc
      N * (m * T) = Q * (T * s) * m := by rw [← hQs]; ac_rfl
      _ = Q * m * m := by rw [hTs]
  letI : NeZero Q := ⟨hQ.ne_zero⟩
  letI : NeZero (twistLevel Q m) := ⟨mul_ne_zero (mul_ne_zero hQ.ne_zero (NeZero.ne m)) (NeZero.ne m)⟩
  let hNm : N * m ∣ twistLevel Q m := Nat.mul_dvd_mul_right hNQm m
  let hmm : m * m ∣ twistLevel Q m := ⟨Q, by simp [twistLevel]; ring⟩
  let F := CuspForm.twist ψ hNm hmm f.toCuspForm
  have hfspace : f.toCuspForm ∈ cuspFormCharSpace 2 f.χ := f.mem_charSpace
  have hFχ : F ∈ cuspFormCharSpace 2 1 := by
    have hsquare : (ψ.toUnitHom.comp (ZMod.unitsMap (dvd_of_mul_left_dvd hmm))) ^ 2 = 1 := by
      ext u
      let v := ZMod.unitsMap (dvd_of_mul_left_dvd hmm) u
      have h := DFunLike.congr_fun hψsq (v : ZMod m)
      rw [MulChar.pow_apply_coe, MulChar.one_apply v.isUnit] at h
      simpa only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom, v] using h
    have h := CuspForm.twist_mem_cuspFormCharSpace ψ hNm hmm hfspace
    rw [hχ, MonoidHom.one_comp, hsquare] at h
    have hone : (1 : (ZMod (twistLevel Q m))ˣ →* ℂˣ) * 1 = 1 := by
      ext u
      simp
    rw [hone] at h
    exact h
  have hF₁ : (qExpansion 1 F).coeff 1 = 1 := by
    dsimp only [F]
    rw [CuspForm.qExpansion_twist_coeff, Nat.cast_one, map_one, f.qExpansion_coeff_one, one_mul]
  have hdep : ∀ d, d ∣ R → 1 < d → (qExpansion 1 F).coeff d = 0 := by
    intro d hd hd1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hpm : p ∣ m := (hp.dvd_mul.mp (hpd.trans (hd.trans hRm))).elim id id
    have hnd : ¬ IsUnit (d : ZMod m) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h ↦ Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpm⟩ h
    dsimp only [F]
    rw [CuspForm.qExpansion_twist_coeff, MulChar.map_nonunit ψ hnd, zero_mul]
  have hgood : ∀ p ∈ R.primeFactors, ¬ p ∣ N → 2 ≤ R.factorization p := by
    intro p hp hpN
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := (hp'.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans hRm)).elim id id
    have hpT : p ∣ T := (hp'.dvd_mul.mp (hTs ▸ hpm)).resolve_right
      (fun hps ↦ hpN (hps.trans hsN))
    exact (hp'.pow_dvd_iff_le_factorization hR0).mp
      (by rw [pow_two]; exact Nat.mul_dvd_mul hpm hpT)
  have hbad : ∀ p ∈ R.primeFactors, p ∣ N → ¬ p ^ 2 ∣ N := by
    intro p hp _ hs
    exact Nat.squarefree_iff_prime_squarefree.mp hN p (Nat.prime_of_mem_primeFactors hp)
      (by simpa [pow_two] using hs)
  obtain ⟨ε, hε, hfr⟩ := exists_frickeOperatorCusp_twist_eq_smul f hχ hQ hQm ψ hψ hψsq hNQm
  refine not_exists_fricke_oldform_with_depleted_divisor_coefficients f hL F hχ hFχ
    (fun p hp hpL ↦ ?_) hF₁ hdep hR hgood hbad ε hε hfr
  have hpN := hpL.coprime_dvd_right (hL ▸ dvd_mul_right N R)
  have hpm := hpL.coprime_dvd_right (dvd_of_mul_left_dvd hmm)
  dsimp only [F]
  rw [CuspForm.heckeTCuspNat_twist_eq_smul ψ hNm hmm hfspace hp hpL
    (f.heckeTCuspNat_eq_eigenvalue_smul hp hpN), hfix p hp hpN hpm]

end
end Paper60.CharacterHeckeWork.CMNext
