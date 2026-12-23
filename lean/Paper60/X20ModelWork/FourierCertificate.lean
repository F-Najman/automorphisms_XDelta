import Paper60.X20ModelWork.Coordinates
import Paper60.IndependentWork.EulerQuotient

/-! The finite Fourier calculation for Yang's level-20 equation. -/

namespace Paper60.X20ModelWork.FourierCertificate

open Polynomial Coordinates IndependentWork.EulerQuotient
open IndependentWork.EulerProductAtCusp (leadingFactors)

/-- The normalized `X` coordinate through degree twenty. -/
def xJet {R : Type*} [Ring R] (q : R) : R :=
  1 + q + 2 * q ^ 2 + 2 * q ^ 3 + 4 * q ^ 4 + 4 * q ^ 5 + 5 * q ^ 6 + 5 * q ^ 7 + 6 *
  q ^ 8 + 5 * q ^ 9 + 5 * q ^ 10 + 3 * q ^ 11 + 2 * q ^ 12 - q ^ 13 - 3 * q ^ 14 - 6 *
  q ^ 15 - 8 * q ^ 16 - 10 * q ^ 17 - 11 * q ^ 18 - 11 * q ^ 19 - 9 * q ^ 20

/-- The normalized eta quotient `Y - 1` through degree twenty. -/
def wJet {R : Type*} [Ring R] (q : R) : R :=
  1 + q + 2 * q ^ 2 + 3 * q ^ 3 + 5 * q ^ 4 + 5 * q ^ 5 + 8 * q ^ 6 + 9 * q ^ 7 + 11 *
  q ^ 8 + 11 * q ^ 9 + 12 * q ^ 10 + 10 * q ^ 11 + 9 * q ^ 12 + 5 * q ^ 13 + q ^ 14 -
  5 * q ^ 15 - 10 * q ^ 16 - 17 * q ^ 17 - 22 * q ^ 18 - 26 * q ^ 19 - 27 * q ^ 20

/-- The difference between the two sides of Yang's level-20 equation. -/
def residual {R : Type*} [Ring R] (x y : R) : R :=
  y ^ 4 + x * y ^ 3 + x * (2 * x - 3) * y ^ 2 - x * (2 * x ^ 2 - 1) * y -
    x ^ 4 * (x - 1)

/-- The cleared residual in the coordinates `u = q⁴X` and `v = q⁵Y`. -/
def normalizedResidual {R : Type*} [Ring R] (q u v : R) : R :=
  v ^ 4 + q * u * v ^ 3 + 2 * q ^ 2 * u ^ 2 * v ^ 2 - 3 * q ^ 6 * u * v ^ 2 -
    2 * q ^ 3 * u ^ 3 * v + q ^ 11 * u * v - u ^ 5 + q ^ 4 * u ^ 4

theorem normalizedResidual_eq {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (u v : K) :
    normalizedResidual q u v = q ^ 20 * residual (u / q ^ 4) (v / q ^ 5) := by
  unfold normalizedResidual residual
  field_simp [hq]
  ring

private theorem dvd_of_coeffs {p : Polynomial ℤ}
    (h : ∀ i : Fin 21, p.coeff i.val = 0) : X ^ 21 ∣ p :=
  Polynomial.X_pow_dvd_iff.mpr fun n hn ↦ h ⟨n, hn⟩

set_option maxHeartbeats 0 in
theorem xJet_certificate : X ^ 21 ∣ prefactorProduct 20 xExponents (X : Polynomial ℤ) -
    xJet X * prefactorProduct 20 (fun i ↦ -xExponents i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, xExponents, xJet, leadingFactors]
  apply dvd_of_coeffs
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

set_option maxHeartbeats 0 in
theorem wJet_certificate : X ^ 21 ∣ prefactorProduct 20 wExponents (X : Polynomial ℤ) -
    wJet X * prefactorProduct 20 (fun i ↦ -wExponents i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, wExponents, wJet, leadingFactors]
  apply dvd_of_coeffs
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

set_option maxHeartbeats 0 in
theorem residual_certificate :
    X ^ 21 ∣ normalizedResidual (X : Polynomial ℤ) (xJet X) (wJet X + X ^ 5) := by
  apply dvd_of_coeffs
  simp only [normalizedResidual, xJet, wJet]
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

end Paper60.X20ModelWork.FourierCertificate
