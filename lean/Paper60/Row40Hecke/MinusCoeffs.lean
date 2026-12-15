import Paper60.Row40Hecke.MinusForms
import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum

/-! # Fourier coefficients of the −1 forms, through a Gaussian-integer model

The coefficients of the normalized weight-one Eisenstein series are twisted divisor sums
(`qExpansion_normalizedCharE1MF_coeff`) with the Bernoulli constant term
(`qExpansion_normalizedCharE1MF_coeff_zero`). All character values lie in ℤ[i], so the
coefficients of `P ψ` are Gaussian integers computed by `decide`. -/

namespace Paper60.Row40Hecke.Minus

open UpperHalfPlane TauCeti TauCeti.EisensteinSeries DirichletCharacter ModularForm
open Paper60.IndependentWork.HeckeInclusion PowerSeries

noncomputable section

/-- The Fourier coefficients of E₁^{1,κ₄₀} in ℤ[i]. -/
def aEaZ (n : ℕ) : GaussianInt :=
  if n = 0 then 1 else ∑ d ∈ n.divisors, (kappa40Z (d : ZMod 40) : GaussianInt)

/-- The Fourier coefficients of E₁^{ψ,κ₈} in ℤ[i]. -/
def aEbZ (ψZ : MulChar (ZMod 5) GaussianInt) (n : ℕ) : GaussianInt :=
  if n = 0 then 0 else
    ∑ d ∈ n.divisors, ψZ ((n / d : ℕ) : ZMod 5) * (ZMod.χ₈ (d : ZMod 8) : GaussianInt)

/-- The Fourier coefficients of `P ψ` in ℤ[i]. -/
def coeffPZ (ψZ : MulChar (ZMod 5) GaussianInt) (n : ℕ) : GaussianInt :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aEaZ p.1 * aEbZ ψZ p.2

private theorem parity_a : (1 : DirichletCharacter ℂ 1) (-1) * kappa40 (-1) = -1 := by
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, kappa40_apply]
  have h : (kappa40Z (-1 : ZMod 40) : GaussianInt) = -1 := by decide
  rw [h, map_neg, map_one]

private theorem parity_b (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ) :
    (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5) (-1) * kappa8 (-1) = -1 := by
  rw [MulChar.ringHomComp_apply, kappa8_apply, ← map_mul]
  have h : ψZ (-1) * (ZMod.χ₈ (-1 : ZMod 8) : GaussianInt) = -1 := by
    rcases hψZ with rfl | rfl <;> decide
  rw [h, map_neg, map_one]

/-- B₁ of (−40/·) is −2. -/
private theorem bernoulli_kappa40 : kappa40.generalizedBernoulli 1 = -2 := by
  have h : ∑ a : ZMod 40, ((kappa40Z a : ℚ)) *
      (((if a = 0 then 40 else a.val : ℕ) : ℚ) / 40 - 2⁻¹) = -2 := by decide +kernel
  have h' := congrArg (algebraMap ℚ ℂ) h
  rw [map_sum, map_neg, map_ofNat] at h'
  rw [generalizedBernoulli, ← h', show (algebraMap ℚ ℂ) (((40 : ℕ) : ℚ) ^ (((1 : ℕ) : ℤ) - 1)) = 1
    by norm_num, one_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [kappa40_apply, map_mul, Polynomial.bernoulli_one]
  simp

theorem coeff_Ea (n : ℕ) : (qExpansion 1 (Ea : ℍ → ℂ)).coeff n = GaussianInt.toComplex (aEaZ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ea, qExpansion_normalizedCharE1MF_coeff_zero _ _ (by norm_num) parity_a kappa40_isPrimitive,
      bernoulli_kappa40]
    simp only [aEaZ, ↓reduceIte]
    norm_num
  · rw [Ea, qExpansion_normalizedCharE1MF_coeff _ _ (by norm_num) parity_a kappa40_isPrimitive hn,
      twistedDivisorSum_apply]
    simp only [aEaZ, hn, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, pow_zero, mul_one, kappa40_apply]

theorem coeff_Eb (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ) (n : ℕ) :
    (qExpansion 1 (Eb (ψZ.ringHomComp GaussianInt.toComplex) : ℍ → ℂ)).coeff n =
      GaussianInt.toComplex (aEbZ ψZ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Eb, qExpansion_normalizedCharE1MF_coeff_zero _ _ (by norm_num) (parity_b ψZ hψZ)
      kappa8_isPrimitive]
    simp only [aEbZ, ↓reduceIte]
    norm_num
  · rw [Eb, qExpansion_normalizedCharE1MF_coeff _ _ (by norm_num) (parity_b ψZ hψZ)
      kappa8_isPrimitive hn, twistedDivisorSum_apply]
    simp only [aEbZ, hn, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pow_zero, mul_one, kappa8_apply, MulChar.ringHomComp_apply, map_mul]

theorem coeff_Pc (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ)
    (hψ : IsPrimitive (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5)) (n : ℕ) :
    (qExpansion 1 (Pc _ hψ : ℍ → ℂ)).coeff n = GaussianInt.toComplex (coeffPZ ψZ n) := by
  rw [coe_Pc, ModularForm.qExpansion_mul_coe one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 40)
    Ea (Eb _), coeff_mul, coeffPZ, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_Ea, coeff_Eb ψZ hψZ, map_mul]

end
end Paper60.Row40Hecke.Minus
