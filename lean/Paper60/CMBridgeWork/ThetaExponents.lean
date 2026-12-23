import Paper60.CMBridgeWork.ThetaMatch

/-! # The part of the predicted level detected by the two Dirichlet conductors

Write C for the conductor of the restriction of the finite part to rational
integers. The two relations D ∣ N C and C ∣ N D follow from the nebentypus.
Consequently local exactness needs a separate argument only where both
discriminant and modulus contribute, or restriction drops the exponent.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms DimensionBridge
open TauCeti HeckeRing.GL2 DirichletCharacter
open scoped NumberField

noncomputable section
variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {g : Newform N 2} {ξ : HeckeChar K σ f}

theorem MatchesAway.conductor_divisors (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) :
    D ∣ N * (finiteRestriction (part ξ)).conductor ∧
      (finiteRestriction (part ξ)).conductor ∣ N * D := by
  have hD : Int.IsFundamentalDiscr (-(D : ℤ)) := hd ▸ Multiquadratic.isFundamentalDiscr_discr hK
  have hD0 : D ≠ 0 := fun h => discr_ne_zero K (by simp [hd,h])
  let J := D * absNorm f
  have : NeZero J := ⟨mul_ne_zero hD0 (absNorm_eq_zero_iff.not.mpr hf)⟩
  have hDJ : D ∣ J := dvd_mul_right _ _
  have h : absNorm f ∣ J := dvd_mul_left _ _
  let ε := epsChar J D
  let ω := changeLevel h (finiteRestriction (part ξ))
  have he : ε.conductor = D := conductor_epsChar hD hDJ
  have hw : ω.conductor = (finiteRestriction (part ξ)).conductor := conductor_changeLevel _ _
  have hc : (ε * ω⁻¹).conductor ∣ N :=
    hg.conductor_dvd hK hd hDJ (hg.level_dvd hK hd hf) (theta_induces_product ξ h hD hDJ)
  constructor
  · have hm := (conductor_mul_dvd_lcm_conductor (ε * ω⁻¹) ω).trans (Nat.lcm_dvd_mul _ _)
    rw [inv_mul_cancel_right, he, hw] at hm
    exact hm.trans (mul_dvd_mul hc (dvd_refl _))
  · have hm := (conductor_mul_dvd_lcm_conductor (ε * ω⁻¹) ε⁻¹).trans (Nat.lcm_dvd_mul _ _)
    rw [mul_comm ε] at hc
    rw [mul_comm ε, mul_inv_cancel_right, conductor_inv, conductor_inv, he, hw] at hm
    exact hm.trans (mul_dvd_mul hc (dvd_refl _))

/-- If the expected exponent exceeds the true one, then the prime is
shared by D and the norm, or restriction to rational integers drops it. -/
theorem MatchesAway.of_exponent_lt (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥)
    {ℓ : ℕ} (h : N.factorization ℓ < (D * absNorm f).factorization ℓ) :
    (ℓ ∣ D ∧ ℓ ∣ absNorm f) ∨
      (finiteRestriction (part ξ)).conductor.factorization ℓ < (absNorm f).factorization ℓ := by
  have hD0 : D ≠ 0 := fun h => discr_ne_zero K (by simp [hd,h])
  have hf0 := absNorm_eq_zero_iff.not.mpr hf
  let c := (finiteRestriction (part ξ)).conductor
  have hc : c ∣ absNorm f := conductor_dvd_level _
  have hc0 := ne_zero_of_dvd_ne_zero hf0 hc
  obtain ⟨h₁,h₂⟩ := hg.conductor_divisors hK hd hf
  have hi := (Nat.factorization_le_iff_dvd hD0 (mul_ne_zero (NeZero.ne N) hc0)).mpr h₁ ℓ
  have hj := (Nat.factorization_le_iff_dvd hc0 (mul_ne_zero (NeZero.ne N) hD0)).mpr h₂ ℓ
  rw [Nat.factorization_mul hD0 hf0, Finsupp.add_apply] at h
  rw [Nat.factorization_mul (NeZero.ne N) hc0, Finsupp.add_apply] at hi
  rw [Nat.factorization_mul (NeZero.ne N) hD0, Finsupp.add_apply] at hj
  by_cases hdv : ℓ ∣ D
  · by_cases hf' : ℓ ∣ absNorm f
    · exact Or.inl ⟨hdv,hf'⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hf', add_zero] at h
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (fun h => h.trans hc) hf'), add_zero] at hi
    exact (h.not_ge hi).elim
  · rw [Nat.factorization_eq_zero_of_not_dvd hdv, zero_add] at h
    rw [Nat.factorization_eq_zero_of_not_dvd hdv, add_zero] at hj
    exact Or.inr (lt_of_le_of_lt hj h)

end
end Paper60.CMBridgeWork.IdealCharacters
