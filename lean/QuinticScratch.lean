import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic
open Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def xJet {R : Type*} [Ring R] (q : R) : R :=
  -1 + 2 * q - 2 * q ^ 2 + 2 * q ^ 4 - 4 * q ^ 5 + 4 * q ^ 6 - 6 * q ^ 8 +
    10 * q ^ 9 - 8 * q ^ 10

def yJet {R : Type*} [Ring R] (q : R) : R :=
  2 - 4 * q + 4 * q ^ 2 + 4 * q ^ 3 - 20 * q ^ 4 + 36 * q ^ 5 - 28 * q ^ 6 -
    24 * q ^ 7 + 108 * q ^ 8 - 168 * q ^ 9 + 116 * q ^ 10

def f16 {R : Type*} [Ring R] (x : R) : R := x * (x ^ 2 + 1) * (x ^ 2 + 2 * x - 1)

theorem jetCheck : ∀ i : Fin 11,
    ((yJet (X : Polynomial ℤ)) ^ 2 - f16 (xJet X)).coeff i.val = 0 := by
  simp only [xJet, yJet, f16]
  ring_nf
  intro i
  fin_cases i <;> norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_neg]

def mx : Fin 8 → ℤ := ![2,-1,-2,0,-2,1,2,0]
def my : Fin 8 → ℤ := ![2,-1,-4,4,-4,2,2,-1]

def leadingFactors {R : Type*} [Ring R] (j : ℕ) (q : R) : R :=
  (1 - q ^ j) * (1 - q ^ (16 - j))
def prefactorProduct {R : Type*} [CommRing R] (e : Fin 8 → ℤ) (q : R) : R :=
  ∏ i : Fin 8, leadingFactors (i.val + 1) q ^ (e i).toNat

theorem dvd11_of_finCheck {p : Polynomial ℤ}
    (h : ∀ i : Fin 11, p.coeff i.val = 0) : X ^ 11 ∣ p :=
  Polynomial.X_pow_dvd_iff.mpr fun n hn ↦ h ⟨n, hn⟩

theorem xCert : X ^ 11 ∣ -prefactorProduct mx (X : Polynomial ℤ) -
    xJet X * prefactorProduct (fun i ↦ -mx i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, mx, xJet, leadingFactors]
  apply dvd11_of_finCheck
  ring_nf
  intro i
  fin_cases i <;> norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_neg]

theorem yCert : X ^ 11 ∣ 2 * prefactorProduct my (X : Polynomial ℤ) -
    yJet X * prefactorProduct (fun i ↦ -my i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, my, yJet, leadingFactors]
  apply dvd11_of_finCheck
  ring_nf
  intro i
  fin_cases i <;> norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_neg]
