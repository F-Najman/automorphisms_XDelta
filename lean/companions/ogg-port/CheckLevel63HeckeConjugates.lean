import CheckLevel63HeckeOrbit
import CheckArithmeticTateGenusRank

/-! # Algebraicity of Fourier coefficients under complex automorphisms

Conjugating a complex linear automorphism by an automorphism of the constants
produces another complex linear automorphism. In genus at least two this is
a finite set. Every Laurent coefficient in the image of an arithmetic function
therefore has finite orbit over the algebraic closure of the rationals. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (K : IntermediateField ℚ (LaurentSeries ℚ))
local notation "Fa" => laurentBaseChange ℚbar K
local notation "Fc" => laurentBaseChange ℂ K

private def conjugateFourierAut (σ : ℂ ≃ₐ[ℚ] ℂ) (b : Fc ≃ₐ[ℂ] Fc) : Fc ≃ₐ[ℂ] Fc where
  toRingEquiv := ((arithmeticRingAut K σ).symm.trans b.toRingEquiv).trans (arithmeticRingAut K σ)
  commutes' c := by
    change arithmeticRingAut K σ (b (arithmeticRingAut K σ.symm (algebraMap ℂ Fc c))) = _
    rw [arithmeticRingAut_algebraMap, b.commutes, arithmeticRingAut_algebraMap, σ.apply_symm_apply]

private theorem conjugateFourierAut_coeff (ι : ℚbar →ₐ[ℚ] ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hs : ∀ a, σ (ι a) = ι a)
    (b : Fc ≃ₐ[ℂ] Fc) (x : Fa) (n : ℤ) :
    (conjugateFourierAut K σ b (complexFourierEmbedding ι K x) : LaurentSeries ℂ).coeff n =
      σ ((b (complexFourierEmbedding ι K x) : LaurentSeries ℂ).coeff n) := by
  let y := complexFourierEmbedding ι K x
  have hy : arithmeticRingAut K σ y = y := by
    apply Subtype.ext
    ext i
    exact hs _
  have hx : (arithmeticRingAut K σ).symm y = y :=
    (arithmeticRingAut K σ).symm_apply_eq.mpr hy.symm
  change (arithmeticRingAut K σ (b ((arithmeticRingAut K σ).symm y)) : LaurentSeries ℂ).coeff n = _
  rw [hx]
  rfl

/-- All coefficients of the image of an arithmetic function under any
automorphism over ℂ are algebraic when the automorphism group is finite. -/
theorem coeff_mem_range_of_finite_fourierAut (ι : ℚbar →ₐ[ℚ] ℂ) [Finite (Fc ≃ₐ[ℂ] Fc)]
    (b : Fc ≃ₐ[ℂ] Fc) (x : Fa) (n : ℤ) :
    (b (complexFourierEmbedding ι K x) : LaurentSeries ℂ).coeff n ∈ Set.range ι := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ ℚbar ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  let coeff (a : Fc ≃ₐ[ℂ] Fc) := (a (complexFourierEmbedding ι K x) : LaurentSeries ℂ).coeff n
  apply mem_range_of_finite_orbit (K := ℚbar) (coeff b)
  apply (Set.finite_range coeff).subset
  rintro _ ⟨σ, rfl⟩
  exact ⟨conjugateFourierAut K (σ.restrictScalars ℚ) b,
    conjugateFourierAut_coeff K ι (σ.restrictScalars ℚ) σ.commutes b x n⟩

/-- Finiteness of the complex function-field group for the modular curve. -/
theorem finite_complexFourierAut (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) :
    Finite (laurentBaseChange ℂ (xHFunctionField N Δ) ≃ₐ[ℂ]
      laurentBaseChange ℂ (xHFunctionField N Δ)) := by
  rw [← genus_complexFourierField_eq_analyticGenus] at hg
  exact TauCeti.finite_algEquiv_of_two_le_genus (intermediateFourierFieldGenerators N Δ).2
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn) hg

#print axioms coeff_mem_range_of_finite_fourierAut
#print axioms finite_complexFourierAut

end
end Paper60.OggPort
