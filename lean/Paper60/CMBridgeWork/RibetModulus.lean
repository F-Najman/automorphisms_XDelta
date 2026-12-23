import Paper60.CMBridgeWork.RibetBound

/-! # Removing primitivity from the Ribet input

A Galois comparison may supply a Hecke character with a convenient ray
modulus. Descending to the primitive character changes only Euler factors
at primes dividing that modulus. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
variable {f g : Ideal (𝓞 K)} {M : ℕ} [NeZero M]

theorem exists_primitive (ξ : HeckeChar K σ f) :
    ∃ x : PrimChar K σ, f ≤ x.1 ∧ ∀ I : Ideal (𝓞 K), I ⊔ f = ⊤ →
      x.2.val.toFun I = ξ.toFun I := by
  induction f using WellFoundedGT.induction with
  | ind f ih =>
    by_cases h : ξ.IsPrimitive
    · exact ⟨⟨f,ξ,h⟩,le_rfl,fun _ _ ↦ rfl⟩
    unfold HeckeChar.IsPrimitive at h
    push Not at h
    obtain ⟨g,η,hfg,he,hne⟩ := h
    obtain ⟨x,hx,hx'⟩ := ih g (lt_of_le_of_ne hfg (Ne.symm hne)) η
    refine ⟨x,hfg.trans hx,fun I hi ↦ ?_⟩
    exact (hx' I (top_unique (hi.ge.trans (sup_le_sup_left hfg _)))).trans (he I hi)

theorem thetaCoeff_eq_of_agree {ξ : HeckeChar K σ f} {η : HeckeChar K σ g}
    (he : ∀ I : Ideal (𝓞 K), I ⊔ f = ⊤ → η.toFun I = ξ.toFun I)
    {n : ℕ} (hn : n.Coprime (absNorm f)) : thetaCoeff ξ n = thetaCoeff η n := by
  unfold thetaCoeff
  refine finsum_congr fun I ↦ finsum_congr fun h ↦ (he I ?_).symm
  apply absNorm_eq_one_iff.mp
  apply Nat.dvd_one.mp
  rw [← hn.gcd_eq_one, ← h]
  exact Nat.dvd_gcd (absNorm_dvd_absNorm_of_le le_sup_left)
    (absNorm_dvd_absNorm_of_le le_sup_right)

theorem MatchesAway.primitive {G : Newform M 2} {ξ : HeckeChar K σ f}
    (h : MatchesAway G ξ) (hf : f ≠ ⊥) :
    ∃ x : PrimChar K σ, f ≤ x.1 ∧ MatchesAway G x.2.val := by
  obtain ⟨x,hx,he⟩ := exists_primitive ξ
  obtain ⟨S,hS⟩ := h
  refine ⟨x,hx,S ∪ (absNorm f).primeFactors,fun p hp hpM hpS ↦ ?_⟩
  have hc : p.Coprime (absNorm f) := hp.coprime_iff_not_dvd.mpr fun hd ↦
    hpS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,hd,absNorm_eq_zero_iff.not.mpr hf⟩))
  obtain ⟨h₁,h₂⟩ := hS p hp hpM fun h ↦ hpS (Finset.mem_union_left _ h)
  exact ⟨h₁.trans (thetaCoeff_eq_of_agree he hc),
    h₂.trans (thetaCoeff_eq_of_agree he (hc.pow_left 2))⟩

/-- It suffices to find a ray modulus, without minimality. -/
def RibetModulus : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (M : ℕ+) (g : Newform M 2), CMThetaForms.HasCMBy g D →
      ∃ (f : Ideal (𝓞 K)) (ξ : HeckeChar K σ f), D * absNorm f ∣ (M : ℕ) ∧ MatchesAway g ξ

theorem RibetModulus.divisibility (hr : RibetModulus) : RibetDivisibility := by
  intro L _ _ τ d hL hd J G hG
  obtain ⟨f,ξ,hf,he⟩ := hr L τ d hL hd J G hG
  have hf0 : f ≠ ⊥ := by
    intro hz
    rw [hz,absNorm_bot,mul_zero] at hf
    exact J.property.ne' (Nat.eq_zero_of_zero_dvd hf)
  obtain ⟨x,hx,ha⟩ := he.primitive hf0
  exact ⟨x,(Nat.mul_dvd_mul_left d (absNorm_dvd_absNorm_of_le hx)).trans hf,ha⟩

/-- With theta modularity the converse needs neither an exact conductor
nor a divisibility bound. -/
def RibetUnramified : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (M : ℕ+) (g : Newform M 2), CMThetaForms.HasCMBy g D →
      ∃ (f : Ideal (𝓞 K)) (ξ : HeckeChar K σ f), f ≠ ⊥ ∧ MatchesAway g ξ

theorem RibetUnramified.away (hr : RibetUnramified) : RibetAway := by
  intro L _ _ τ d hL hd J G hG
  obtain ⟨f,ξ,hf,he⟩ := hr L τ d hL hd J G hG
  obtain ⟨x,hx,ha⟩ := he.primitive hf
  exact ⟨x,fun h ↦ hf (bot_unique (hx.trans h.le)),ha⟩

theorem ribetHeckeCount_of_unramified (ht : ThetaModularity) (hr : RibetUnramified) :
    DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_away ht hr.away

open UpperHalfPlane in
/-- The good-prime comparison can be proved by matching traces and determinants.
For weight two the determinant on the newform side is p times the nebentypus. -/
theorem matchesAway_iff_trace_det {D : ℕ} (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (G : Newform M 2) (ξ : HeckeChar K σ f) :
    MatchesAway G ξ ↔ ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → ∀ hpM : p.Coprime M,
      ¬p ∣ D → p ∉ S → (qExpansion 1 G.toCuspForm).coeff p = thetaCoeff ξ p ∧
        (G.χ (ZMod.unitOfCoprime p hpM) : ℂ) * p =
          (kroneckerSym (-(D : ℤ)) p : ℂ) * ξ.toFun (span {(p : 𝓞 K)}) := by
  have he (p : ℕ) (hp : p.Prime) (hpM : p.Coprime M) (hpD : ¬p ∣ D)
      (ht : (qExpansion 1 G.toCuspForm).coeff p = thetaCoeff ξ p) :
      (G.χ (ZMod.unitOfCoprime p hpM) : ℂ) * p =
        (kroneckerSym (-(D : ℤ)) p : ℂ) * ξ.toFun (span {(p : 𝓞 K)}) ↔
      (qExpansion 1 G.toCuspForm).coeff (p ^ 2) = thetaCoeff ξ (p ^ 2) := by
    have hc := char_prime_eq_coeff G hp hpM
    norm_num at hc
    have hm := (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)).mp hc
    rw [hm,ht,← pow_two,← thetaCoeff_prime_sq_sub_thetaCoeff_sq hK hd ξ hp hpD,
      sub_right_inj]
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨S,fun p hp hpM hpD hpS ↦ ?_⟩
    obtain ⟨ht,h₂⟩ := hS p hp hpM hpS
    exact ⟨ht,(he p hp hpM hpD ht).mpr h₂⟩
  · rintro ⟨S,hS⟩
    have hD : Int.IsFundamentalDiscr (-(D : ℤ)) := hd ▸ Multiquadratic.isFundamentalDiscr_discr hK
    have hd0 : D ≠ 0 := fun h ↦ hD.ne_zero (by simp [h])
    refine ⟨S ∪ D.primeFactors,fun p hp hpM hpS ↦ ?_⟩
    have hpD : ¬ p ∣ D := fun h ↦ hpS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,h,hd0⟩))
    obtain ⟨ht,h₂⟩ := hS p hp hpM hpD (fun h ↦ hpS (Finset.mem_union_left _ h))
    exact ⟨ht,(he p hp hpM hpD ht).mp h₂⟩

theorem cm_upper_of_modulus (hr : RibetModulus) {N : ℕ} [NeZero N]
    {χ : (ZMod N)ˣ →* ℂˣ} (hχ : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ :=
  cm_upper hr.divisibility hχ

end Paper60.CMBridgeWork.IdealCharacters
