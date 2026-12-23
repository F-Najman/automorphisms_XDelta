import Paper60.X18ModelWork.Coordinates
import Mathlib.Algebra.Polynomial.Div

/-! The finite calculation needed to check Yang's relation at the cusp at infinity.
The first discarded Euler factors occur beyond degree twelve. -/

namespace Paper60.X18ModelWork.FourierCertificate

open Polynomial Coordinates

/-- The two leading Euler factors of the Siegel function indexed by `j/18`. -/
def leadingFactors {R : Type*} [Ring R] (j : ℕ) (q : R) : R :=
  (1 - q ^ j) * (1 - q ^ (18 - j))

def prefactorProduct {R : Type*} [CommRing R] (e : Fin 9 → ℤ) (q : R) : R :=
  ∏ i : Fin 9, leadingFactors (i.val + 1) q ^ (e i).toNat

/-- Truncated coefficients of the product with exponents `xExponents`, after removing `q⁻³`. -/
def xJet {R : Type*} [Ring R] (q : R) : R :=
  1 + q + 2 * q ^ 2 + 3 * q ^ 3 + 3 * q ^ 4 + 3 * q ^ 5 + 4 * q ^ 6 +
    3 * q ^ 7 + 3 * q ^ 8 + 2 * q ^ 9 + q ^ 10 - q ^ 11 - 2 * q ^ 12

/-- Truncated coefficients of the product with exponents `wExponents`, after removing `q⁻⁴`. -/
def wJet {R : Type*} [Ring R] (q : R) : R :=
  1 + q + 2 * q ^ 2 + 3 * q ^ 3 + 5 * q ^ 4 + 5 * q ^ 5 + 7 * q ^ 6 +
    7 * q ^ 7 + 8 * q ^ 8 + 7 * q ^ 9 + 6 * q ^ 10 + 3 * q ^ 11 + q ^ 12

private theorem dvd13_of_coeffs {p : Polynomial ℤ}
    (h : ∀ i : Fin 13, p.coeff i.val = 0) : X ^ 13 ∣ p :=
  Polynomial.X_pow_dvd_iff.mpr fun n hn ↦ h ⟨n, hn⟩

set_option maxHeartbeats 0 in
theorem xJet_certificate : X ^ 13 ∣ prefactorProduct xExponents (X : Polynomial ℤ) -
    xJet X * prefactorProduct (fun i ↦ -xExponents i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, xExponents, xJet, leadingFactors]
  apply dvd13_of_coeffs
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

set_option maxHeartbeats 0 in
theorem wJet_certificate : X ^ 13 ∣ prefactorProduct wExponents (X : Polynomial ℤ) -
    wJet X * prefactorProduct (fun i ↦ -wExponents i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, wExponents, wJet, leadingFactors]
  apply dvd13_of_coeffs
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

/-- Yang's cubic residual multiplied by `q¹²`, in the pole-normalized coordinates. -/
def normalizedResidual {R : Type*} [Ring R] (q u v : R) : R :=
  v ^ 3 + q * u * v ^ 2 + 2 * q ^ 2 * u ^ 2 * v - 2 * q ^ 5 * u * v -
    u ^ 4 + 3 * q ^ 3 * u ^ 3 - 2 * q ^ 6 * u ^ 2

/-- The difference between the two sides of Yang's cubic equation. -/
def cubicResidual {R : Type*} [Ring R] (x y : R) : R :=
  y ^ 3 + x * y ^ 2 + (2 * x ^ 2 - 2 * x) * y - (x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2)

theorem normalizedResidual_eq {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (u v : K) :
    normalizedResidual q u v =
      let x := u / q ^ 3
      let y := v / q ^ 4
      q ^ 12 * cubicResidual x y := by
  unfold normalizedResidual cubicResidual
  dsimp only
  field_simp [hq]
  ring

set_option maxHeartbeats 0 in
theorem residual_certificate :
    X ^ 13 ∣ normalizedResidual (X : Polynomial ℤ) (xJet X) (wJet X - X ^ 4) := by
  apply dvd13_of_coeffs
  simp only [normalizedResidual, xJet, wJet]
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

end Paper60.X18ModelWork.FourierCertificate
