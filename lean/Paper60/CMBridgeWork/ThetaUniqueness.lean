import Paper60.CMBridgeWork.CharacterMultiplicity
import Paper60.CMBridgeWork.ThetaPrimeSquare

/-! # Uniqueness in Proposition 6.1

No newform theory is needed for injectivity. Equality of the coefficients at
primes and their squares outside any finite set is already sufficient. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

variable {D : ℕ} {g : Ideal (𝓞 K)}

private theorem prime_below {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ span {(p : 𝓞 K)} ≤ P := by
  have hn := absNorm_eq_zero_iff.not.mpr h0
  have he : (∏ p ∈ (absNorm P).primeFactors,
      (p : 𝓞 K) ^ (absNorm P).factorization p) ∈ P := by
    have e : (∏ p ∈ (absNorm P).primeFactors, p ^ (absNorm P).factorization p) = absNorm P :=
      Nat.prod_factorization_pow_eq_self hn
    have e' := congrArg (fun n : ℕ ↦ (n : 𝓞 K)) e
    simp only [Nat.cast_prod,Nat.cast_pow] at e'
    rw [e']
    exact absNorm_mem P
  obtain ⟨p,hp,h⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact ⟨p,Nat.prime_of_mem_primeFactors hp,
    (span_singleton_le_iff_mem _).mpr (hP.mem_of_pow_mem _ h)⟩

private theorem split_values (ξ : HeckeChar K σ f) (η : HeckeChar K σ g)
    (hf : f ≠ ⊥) (hg : g ≠ ⊥) {P Q : Ideal (𝓞 K)} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hne : P ≠ Q)
    (ha : ξ.toFun P + ξ.toFun Q = η.toFun P + η.toFun Q)
    (hb : ξ.toFun P ^ 2 + ξ.toFun (P*Q) + ξ.toFun Q ^ 2 =
      η.toFun P ^ 2 + η.toFun (P*Q) + η.toFun Q ^ 2) :
    ξ.toFun P = η.toFun P ∧ ξ.toFun Q = η.toFun Q := by
  rw [ξ.map_mul,η.map_mul] at hb
  have e : (ξ.toFun P - η.toFun P) * (ξ.toFun P - η.toFun Q) = 0 := by
    linear_combination hb - (ξ.toFun Q + η.toFun P + η.toFun Q) * ha
  rcases mul_eq_zero.mp e with h | h
  · have eq := sub_eq_zero.mp h
    rw [eq] at ha
    exact ⟨eq,add_left_cancel ha⟩
  · have h₁ := sub_eq_zero.mp h
    rw [h₁, add_comm] at ha
    have h₂ := add_right_cancel ha
    have e₁ := prime_separation ξ η hf hg hP hQ hne h₁
    have e₂ := prime_separation ξ η hf hg hQ hP hne.symm h₂
    exact ⟨e₁.trans (e₂.symm.trans h₂),e₂.trans (e₁.symm.trans h₁)⟩

theorem eq_prime_of_coefficients (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (η : HeckeChar K σ g) (hf : f ≠ ⊥) (hg : g ≠ ⊥)
    (R : Ideal (𝓞 K)) (hR : Prime R)
    (he : ∀ p : ℕ, p.Prime → span {(p : 𝓞 K)} ≤ R → thetaCoeff ξ p = thetaCoeff η p ∧
      thetaCoeff ξ (p^2) = thetaCoeff η (p^2)) :
    ξ.toFun R = η.toFun R := by
  have hr := Ideal.isPrime_of_prime hR
  obtain ⟨p,hp,hpr⟩ := prime_below hr hR.ne_zero
  obtain ⟨h₁,h₂⟩ := he p hp hpr
  cases ht : DimensionBridge.splitType D p with
  | inert =>
    obtain ⟨hP,hn⟩ := inert_prime_ideal hK hd hp ht
    have hz : span {(p : 𝓞 K)} ≠ ⊥ := by
      rw [ne_eq,span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
    rw [thetaCoeff_inert_prime_sq ξ hp hP hn, thetaCoeff_inert_prime_sq η hp hP hn,
      (hP.isMaximal hz).eq_of_le hr.ne_top hpr] at h₂
    exact h₂
  | ram =>
    obtain ⟨P,hP,hn,hs⟩ := ramified_prime_ideal hK hd hp ht
    rw [thetaCoeff_ramified_prime ξ hp P hP hn hs,thetaCoeff_ramified_prime η hp P hP hn hs] at h₁
    rw [hs,pow_two,hr.mul_le,or_self] at hpr
    rw [← (hP.isMaximal (absNorm_eq_zero_iff.not.mp (hn ▸ hp.ne_zero))).eq_of_le hr.ne_top hpr]
    exact h₁
  | split =>
    obtain ⟨P,Q,hP,hQ,hne,hn,hn',hs⟩ := split_prime_ideals hK hd hp ht
    rw [thetaCoeff_split_prime ξ hp P Q hP hQ hne hn hn' hs,
      thetaCoeff_split_prime η hp P Q hP hQ hne hn hn' hs] at h₁
    rw [thetaCoeff_split_prime_sq ξ hp P Q hP hQ hne hn hn' hs,
      thetaCoeff_split_prime_sq η hp P Q hP hQ hne hn hn' hs] at h₂
    have e := split_values ξ η hf hg hP hQ hne h₁ h₂
    rw [hs,hr.mul_le] at hpr
    rcases hpr with h | h
    · rw [← (hP.isMaximal (absNorm_eq_zero_iff.not.mp (hn ▸ hp.ne_zero))).eq_of_le hr.ne_top h]
      exact e.1
    · rw [← (hQ.isMaximal (absNorm_eq_zero_iff.not.mp (hn' ▸ hp.ne_zero))).eq_of_le hr.ne_top h]
      exact e.2

/-- Agreement outside a finite set suffices even without modularity of theta series. -/
theorem primitive_eq_of_coefficients_away (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (x y : PrimChar K σ) (hx : x.1 ≠ ⊥) (hy : y.1 ≠ ⊥)
    (S : Finset ℕ) (he : ∀ p : ℕ, p.Prime → p ∉ S →
      thetaCoeff x.2.val p = thetaCoeff y.2.val p ∧
      thetaCoeff x.2.val (p^2) = thetaCoeff y.2.val (p^2)) : x = y := by
  let a := ∏ p ∈ S.filter Nat.Prime, span {(p : 𝓞 K)}
  let b := x.1 * y.1 * a
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    rw [Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have hb : b ≠ ⊥ := mul_ne_zero (mul_ne_zero hx hy) ha
  apply primitive_ext_away x y hb (Ideal.mul_le_left.trans Ideal.mul_le_left)
    (Ideal.mul_le_left.trans Ideal.mul_le_right)
  intro I
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun _ ↦ x.2.val.map_bot.trans y.2.val.map_bot.symm
  | h₂ I h =>
    intro _
    rw [Ideal.isUnit_iff.mp h,x.2.val.map_top,y.2.val.map_top]
  | h₃ I P _ hP ih =>
    intro hi
    have hc : I ⊔ b = ⊤ := top_unique (hi.ge.trans (sup_le_sup Ideal.mul_le_right le_rfl))
    rw [x.2.val.map_mul,y.2.val.map_mul,ih hc]
    congr 1
    apply eq_prime_of_coefficients hK hd _ _ hx hy P hP
    intro p hp hpr
    apply he p hp
    intro hpS
    have hap : a ≤ span {(p : 𝓞 K)} :=
      Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpS,hp⟩))
    exact (Ideal.isPrime_of_prime hP).ne_top (top_unique
      (hi.ge.trans (sup_le Ideal.mul_le_left (Ideal.mul_le_right.trans (hap.trans hpr)))))

/-- Two primitive Hecke characters with the same prime and prime-square theta
coefficients are equal, including their conductors. -/
theorem primitive_eq_of_coefficients (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (x y : PrimChar K σ) (hx : x.1 ≠ ⊥) (hy : y.1 ≠ ⊥)
    (he : ∀ p : ℕ, p.Prime → thetaCoeff x.2.val p = thetaCoeff y.2.val p ∧
      thetaCoeff x.2.val (p^2) = thetaCoeff y.2.val (p^2)) : x = y := by
  exact primitive_eq_of_coefficients_away hK hd x y hx hy ∅ (fun p hp _ ↦ he p hp)

open TauCeti HeckeRing.GL2 in
theorem unique_theta_character (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    {M : ℕ+} (G : Newform M 2) (x y : PrimChar K σ)
    (hx : (M : ℕ) = D * absNorm x.1 ∧ IsThetaOf G x.2.val)
    (hy : (M : ℕ) = D * absNorm y.1 ∧ IsThetaOf G y.2.val) : x = y := by
  apply primitive_eq_of_coefficients hK hd x y
  · intro h
    exact M.property.ne' (by change (M : ℕ) = 0; rw [hx.1,h,absNorm_bot,mul_zero])
  · intro h
    exact M.property.ne' (by change (M : ℕ) = 0; rw [hy.1,h,absNorm_bot,mul_zero])
  · intro p hp
    exact ⟨(hx.2 ⟨p,hp.pos⟩).symm.trans (hy.2 _),
      (hx.2 ⟨p^2,pow_pos hp.pos _⟩).symm.trans (hy.2 _)⟩

end
end Paper60.CMBridgeWork.IdealCharacters
