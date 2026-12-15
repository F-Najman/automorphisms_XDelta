import Paper60.CMBridgeWork.ThetaLevel
import Paper60.CMBridgeWork.ThetaNewAt
import Paper60.CMBridgeWork.ThetaPetersson

/-! # Exact conductor and newness for primitive Hecke characters

At a hypothetical lost prime power the translation sums vanish on the
theta series and its Fricke transform. This makes the series new at that
prime, contradicting the description of its old space by its primitive
associate. No squarefreeness or conductor bound is assumed.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2 UpperHalfPlane
open scoped NumberField

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {g : Newform N 2} {ξ : HeckeChar K σ f}

/-- A primitive match outside a finite set determines the exact level and all
positive Fourier coefficients, even at the bad primes. -/
theorem MatchesAway.exact_of_primitive (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hf : f ≠ ⊥) (hξ : ξ.IsPrimitive) : N = D * absNorm f ∧ IsThetaOf g ξ := by
  have hd0 : D ≠ 0 := fun h => discr_ne_zero K (by simp [hd,h])
  have hM := mul_ne_zero hd0 (absNorm_eq_zero_iff.not.mpr hf)
  have : NeZero (D * absNorm f) := ⟨hM⟩
  obtain ⟨G,-,-,hG⟩ := exists_theta_eigenform hK hd ξ (M := D * absNorm f) rfl
  apply (hg.dvd_level_iff hK hd hf).mp
  rw [← Nat.factorization_le_iff_dvd hM (NeZero.ne N)]
  intro p
  by_cases hp : p.Prime
  · apply le_of_not_gt
    intro hlt
    obtain ⟨hF,hW⟩ := hg.vanishing_of_exponent_lt hK hd hξ rfl hp hlt hG
    exact hg.not_factorization_lt_of_newAt hK hd rfl hG hp
      (newAt_of_translate_sums_zero hp hF hW) hlt
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Every primitive character gives a normalized weight-two newform of the
predicted level with its complete theta expansion. -/
theorem thetaModularity : ThetaModularity := by
  intro K _ _ σ D hK hd x M hM
  have hf : x.1 ≠ ⊥ := fun h => NeZero.ne (M : ℕ) (by rw [hM,h,absNorm_bot,mul_zero])
  obtain ⟨L,hL,g,-,-,hg,-,hfull⟩ := exists_theta_newform_at_divisor hK hd x.2.val hM
  have he : L = (M : ℕ) := (hg.exact_of_primitive hK hd hf x.2.property).1.trans hM.symm
  subst L
  exact ⟨g,hfull rfl⟩

/-- The converse requires only primitive matches away from a finite set.
The conductor bound follows from newness. -/
theorem ribetModulus_iff_away : RibetModulus ↔ RibetAway :=
  ribetModulus_iff_away_and_modularity.trans (and_iff_left thetaModularity)

theorem heckeRibet_iff_away :
    (∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
      Module.finrank ℚ K = 2 → discr K = -(D : ℤ) → HeckeRibet K σ D) ↔ RibetAway :=
  heckeRibet_iff_ribetModulus.trans ribetModulus_iff_away

theorem RibetAway.heckeCount (h : RibetAway) : DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_modulus (ribetModulus_iff_away.mpr h)

end Paper60.CMBridgeWork.IdealCharacters
