import Paper60.CharacterHeckeWork.CMNext.SquarefreeTwist
import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-! A nontrivial primitive quadratic twist cannot take a weight-two newform
of trivial character and squarefree level to another such newform. The two
levels may be different, and a finite set of primes may be omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper60.CharacterHeckeWork.CMNext

open UpperHalfPlane HeckeRing.GL2 TauCeti CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped MatrixGroups TauCeti.ExactDivisor

noncomputable section

private theorem coprime_away {N m : ℕ} (hN : Squarefree N) :
    (N / N.gcd m).Coprime m := by
  by_contra hn
  obtain ⟨p, hp, hpQ, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd := Nat.gcd_dvd_left N m
  have hps : p ∣ N.gcd m := Nat.dvd_gcd (hpQ.trans (Nat.div_dvd_of_dvd hd)) hpm
  exact Nat.squarefree_iff_prime_squarefree.mp hN p hp
    (Nat.div_mul_cancel hd ▸ Nat.mul_dvd_mul hpQ hps)

private theorem away_dvd {N D m : ℕ} (hN : Squarefree N) (h : N ∣ D * m * m) :
    N / N.gcd m ∣ D / D.gcd m := by
  have hc := coprime_away (m := m) hN
  have hd := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N m)).trans h
  have hd' := hc.dvd_of_dvd_mul_right (hc.dvd_of_dvd_mul_right hd)
  apply (hc.coprime_dvd_right (Nat.gcd_dvd_right D m)).dvd_of_dvd_mul_right
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left D m)]

/-- Squarefree primitive levels agree off the twisting modulus. Twisting
back gives the reverse divisibility, even for a nonquadratic character. -/
theorem squarefree_primitiveTwistLevel_away {D N m : ℕ} [NeZero D] [NeZero m]
    (f : Newform D 2) (ψ : DirichletCharacter ℂ m)
    (hD : Squarefree D) (hN : Squarefree N) (h : N = f.primitiveTwistLevel ψ) :
    D / D.gcd m = N / N.gcd m := by
  subst N
  apply Nat.dvd_antisymm (away_dvd hD _) (away_dvd hN _)
  · have hback := (f.primitiveTwist ψ).primitiveTwistLevel_dvd ψ⁻¹
      (L := f.primitiveTwistLevel ψ * m * m) (dvd_mul_right _ _)
      ⟨f.primitiveTwistLevel ψ, by ring⟩
    rwa [f.primitiveTwistLevel_primitiveTwist_inv ψ] at hback
  · exact f.primitiveTwistLevel_dvd ψ (dvd_mul_right _ _) ⟨D, by ring⟩

private theorem quadratic_units {m L : ℕ} (ψ : DirichletCharacter ℂ m)
    (hs : ψ ^ 2 = 1) (hm : m ∣ L) : (ψ.toUnitHom.comp (ZMod.unitsMap hm)) ^ 2 = 1 := by
  ext u
  let v := ZMod.unitsMap hm u
  have h := DFunLike.congr_fun hs (v : ZMod m)
  rw [MulChar.pow_apply_coe, MulChar.one_apply v.isUnit] at h
  simpa only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
    Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom, v] using h

/-- At squarefree source and target levels, Fricke and the inverse Euler
coefficients of the target rule out every nontrivial quadratic twist. -/
theorem not_cofinite_quadratic_twist_of_squarefree {D N m : ℕ}
    [NeZero D] [NeZero N] [NeZero m] (f : Newform D 2) (g : Newform N 2)
    (hχ : f.χ = 1) (hgχ : g.χ = 1) (hD : Squarefree D) (hN : Squarefree N)
    (hm : 1 < m) (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1)
    (B : Finset ℕ)
    (htwist : ∀ p : ℕ, p.Prime → p.Coprime D → p.Coprime N → p.Coprime m → p ∉ B →
      (qExpansion 1 g.toCuspForm).coeff p =
        ψ (p : ZMod m) * (qExpansion 1 f.toCuspForm).coeff p) : False := by
  let L := D * N * m
  let : NeZero L := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne D) (NeZero.ne N)) (NeZero.ne m)⟩
  have hDL : D ∣ L := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hNL : N ∣ L := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hmL : m ∣ L := dvd_mul_left _ _
  obtain ⟨hlevel, hform⟩ := f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    ψ g hNL hDL hmL (by rw [hχ, hgχ, quadratic_units ψ hψsq]; ext u; simp) (S := B)
    (fun p hp hc => htwist p hp (hc.coprime_dvd_right hDL) (hc.coprime_dvd_right hNL)
      (hc.coprime_dvd_right hmL))
  let s := N.gcd m
  let Q := N / s
  let T := m / s
  let R := m * T
  have hsN : s ∣ N := Nat.gcd_dvd_left N m
  have hsm : s ∣ m := Nat.gcd_dvd_right N m
  have hQs : Q * s = N := Nat.div_mul_cancel hsN
  have hTs : T * s = m := Nat.div_mul_cancel hsm
  have hQm : Q.Coprime m := coprime_away hN
  have hQD : Q * D.gcd m = D := by
    rw [show Q = D / D.gcd m from
      (squarefree_primitiveTwistLevel_away f ψ hD hN hlevel).symm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left D m)
  have hQ : Q ∥ D := by
    refine ⟨⟨D.gcd m, hQD.symm⟩, ?_⟩
    have hQpos : 0 < Q := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hQD ▸ NeZero.ne D))
    rw [show D / Q = D.gcd m by
      exact (congrArg (· / Q) hQD.symm).trans (Nat.mul_div_cancel_left _ hQpos)]
    exact hQm.coprime_dvd_right (Nat.gcd_dvd_right D m)
  have hDQm : D ∣ Q * m := hQD ▸ Nat.mul_dvd_mul_left Q (Nat.gcd_dvd_right D m)
  have hR0 : R ≠ 0 := mul_ne_zero (NeZero.ne m) (left_ne_zero_of_mul (hTs ▸ NeZero.ne m))
  have hR : 1 < R := hm.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hR0) (dvd_mul_right m T))
  have hRm : R ∣ m * m := Nat.mul_dvd_mul_left m (Nat.div_dvd_of_dvd hsm)
  have hL : N * R = twistLevel Q m := by
    dsimp [R, twistLevel]
    calc
      N * (m * T) = Q * (T * s) * m := by rw [← hQs]; ac_rfl
      _ = Q * m * m := by rw [hTs]
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (twistLevel Q m) := ⟨mul_ne_zero (mul_ne_zero hQ.ne_zero (NeZero.ne m)) (NeZero.ne m)⟩
  let hDm : D * m ∣ twistLevel Q m := Nat.mul_dvd_mul_right hDQm m
  let hmm : m * m ∣ twistLevel Q m := ⟨Q, by simp [twistLevel]; ring⟩
  let F := CuspForm.twist ψ hDm hmm f.toCuspForm
  have hfspace : f.toCuspForm ∈ cuspFormCharSpace 2 f.χ := f.mem_charSpace
  have hFχ : F ∈ cuspFormCharSpace 2 1 := by
    have hsquare := quadratic_units ψ hψsq (dvd_of_mul_left_dvd hmm)
    have h := CuspForm.twist_mem_cuspFormCharSpace ψ hDm hmm hfspace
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
  obtain ⟨ε, hε, hfr⟩ := exists_frickeOperatorCusp_twist_eq_smul f hχ hQ hQm ψ hψ hψsq hDQm
  refine not_exists_fricke_oldform_with_depleted_divisor_coefficients g hL F hgχ hFχ
    (fun p hp hpL ↦ ?_) hF₁ hdep hR hgood hbad ε hε hfr
  have hpD := hpL.coprime_dvd_right (dvd_of_mul_right_dvd hDm)
  have hpN := hpL.coprime_dvd_right (hL ▸ dvd_mul_right N R)
  have hpm := hpL.coprime_dvd_right (dvd_of_mul_left_dvd hmm)
  dsimp only [F]
  rw [CuspForm.heckeTCuspNat_twist_eq_smul ψ hDm hmm hfspace hp hpL
    (f.heckeTCuspNat_eq_eigenvalue_smul hp hpD)]
  have he := congrArg (fun z : UpperHalfPlane → ℂ => (qExpansion 1 z).coeff p) hform
  change (qExpansion 1 g.toCuspForm).coeff p = (qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff p at he
  rw [f.qExpansion_coeff_primitiveTwist ψ hp hpD hpm] at he
  rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpD,
    ← g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN]
  exact congrArg (fun z : ℂ => z • F) he.symm

#print axioms squarefree_primitiveTwistLevel_away
#print axioms not_cofinite_quadratic_twist_of_squarefree

end
end Paper60.CharacterHeckeWork.CMNext
