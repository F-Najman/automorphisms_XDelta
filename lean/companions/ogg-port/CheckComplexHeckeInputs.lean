import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll

set_option autoImplicit false

/-! Pullback and norm inputs over `ℂ` for both orientations of the native Hecke correspondence. -/

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve
open scoped MatrixGroups

open P2MW.S_ModularCurve_heckeDiamondInputsHAll.A2HDIH
  (T_mem_inf hasPrincipalDivisors_of_exists finiteAlong_of_exists isIntegral_of_finiteAlong
    heckeBetaHDefined)

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]

local notation "K" => laurentBaseChange ℂ (xHFunctionField M H)
local notation "K'" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))

private theorem complexHeckeTop_finiteOverGenerator :
    ∃ x : K', Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set K')) K' := by
  have : NeZero (M * ℓ) := NeZero.mul
  have : (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)).FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := Gamma1 (M * ℓ))
    exact le_inf ((Gamma1_le_of_dvd (dvd_mul_right M ℓ)).trans (Gamma1_le_GammaH M H))
      (Gamma1_le_Gamma0 _)
  exact JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
    (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)) T_mem_inf

/-- The complex Fourier field of the top curve has principal divisors. -/
theorem complexHeckeTop_hasPrincipalDivisors : HasPrincipalDivisors ℂ K' :=
  hasPrincipalDivisors_of_exists (complexHeckeTop_finiteOverGenerator M H ℓ)

/-- Each complex degeneracy map makes the top field a finite extension of the bottom field. -/
theorem complexHecke_finiteAlong (φ : K →ₐ[ℂ] K') : FiniteAlong ℂ φ := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  have h := JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
    (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
  exact finiteAlong_of_exists (complexHeckeTop_finiteOverGenerator M H ℓ)
    (h.imp fun _ hx ↦ hx.1) φ

/-- The top field is integral along either complex degeneracy map. -/
theorem complexHecke_isIntegral (φ : K →ₐ[ℂ] K') : φ.toRingHom.IsIntegral :=
  isIntegral_of_finiteAlong φ (complexHecke_finiteAlong M H ℓ φ)

/-- The degree identity needed for pullback holds along either degeneracy map. -/
theorem complexHecke_fundamentalIdentityAlong (φ : K →ₐ[ℂ] K')
    (hφ : φ.toRingHom.IsIntegral) :
    let := complexHeckeTop_hasPrincipalDivisors M H ℓ
    FundamentalIdentityAlong ℂ φ hφ := by
  let := complexHeckeTop_hasPrincipalDivisors M H ℓ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact AlgebraicCurve.fundamentalIdentityAlong φ hφ (complexHecke_finiteAlong M H ℓ φ)
    (AlgebraicCurve.separableAlong_of_charZero φ hφ)

/-- The norm formula needed for pushforward holds along either degeneracy map. -/
theorem complexHecke_normFormulaAlong (φ : K →ₐ[ℂ] K') (hfin : FiniteAlong ℂ φ) :
    NormFormulaAlong ℂ φ hfin := by
  let := complexHeckeTop_hasPrincipalDivisors M H ℓ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact AlgebraicCurve.normFormulaAlong φ hfin
    (AlgebraicCurve.separableAlong_of_charZero φ (complexHecke_isIntegral M H ℓ φ))

omit [NeZero M] in
/-- The native second degeneracy map is defined by the substitution `q ↦ q^ℓ`. -/
theorem complexHecke_betaDefined : HeckeBetaHDefined M H ℓ :=
  heckeBetaHDefined

/-- The native Hecke endomorphism over `ℂ` has its correspondence inputs. -/
theorem complexHeckeInputsHAlong : HeckeInputsHAlong ℂ M H ℓ := by
  let := complexHeckeTop_hasPrincipalDivisors M H ℓ
  exact heckeInputsHAlong_intro (complexHecke_betaDefined M H ℓ)
    (complexHecke_isIntegral M H ℓ _) (complexHecke_isIntegral M H ℓ _)
    (complexHecke_fundamentalIdentityAlong M H ℓ _ _) (complexHecke_finiteAlong M H ℓ _)
    (complexHecke_normFormulaAlong M H ℓ _ _)

#print axioms complexHeckeTop_hasPrincipalDivisors
#print axioms complexHecke_finiteAlong
#print axioms complexHecke_isIntegral
#print axioms complexHecke_fundamentalIdentityAlong
#print axioms complexHecke_normFormulaAlong
#print axioms complexHecke_betaDefined
#print axioms complexHeckeInputsHAlong

end
end Paper60.OggPort
