import Paper60.Hecke127Work.Row0
import Paper60.Hecke127Work.Row1
import Paper60.Hecke127Work.Row2
import Paper60.Hecke127Work.Row3
import Paper60.Hecke127Work.Row4
import Paper60.Hecke127Work.Row5
import Paper60.Hecke127Work.Row6
import Paper60.Hecke127Work.MatrixCubic
import Paper60.Hecke127Work.Semisimple

/-! # The Hecke operator at 127 on the genus-nine level-63 curve

`T` is the genuine weight-two Hecke operator at 127 on the cusp forms for
Δ₆₃ = ⟨−1, 37, 59⟩ (`Paper60.Level63.HeckeAt127.T`), and `cuspBasis` is the basis of nine
eta and residue forms. The 63 eta coefficients at 127 times the pivots are certified in
`Row0`–`Row6` from the exact Euler products. This gives the matrix of `T`, its
characteristic polynomial X³(X − 8)²(X + 16)⁴ and the cubic T(T − 8)(T + 16) = 0.

`semisimple_of_hecke127` (in `Semisimple`) is the separate linear-algebra implication
used for Frobenius. Its hypotheses are not established here for the Tate module. -/

namespace Paper60.Level63.HeckeAt127

open UpperHalfPlane Polynomial
open scoped UpperHalfPlane ModularForm

/-- The 63 Fourier coefficients of the seven eta quotients at 127 times the nine pivots. -/
theorem eta_samples (i : Fin 7) (j : Fin 9) :
    (qExpansion 1 (etaCuspForm i : ℍ → ℂ)).coeff (sampleIndex j) = (etaSamples i j : ℂ) := by
  fin_cases i
  · exact Row0.eta_samples j
  · exact Row1.eta_samples j
  · exact Row2.eta_samples j
  · exact Row3.eta_samples j
  · exact Row4.eta_samples j
  · exact Row5.eta_samples j
  · exact Row6.eta_samples j

/-- The matrix of the Hecke operator at 127 in the basis of nine cusp forms. -/
theorem toMatrix_T_eq :
    LinearMap.toMatrix cuspBasis cuspBasis T = heckeMatrix.map (Int.castRingHom ℂ) :=
  toMatrix_T_of_eta_samples eta_samples

/-- The characteristic polynomial of the matrix of the Hecke operator at 127. -/
theorem charpoly_T :
    (LinearMap.toMatrix cuspBasis cuspBasis T).charpoly =
      X ^ 3 * (X - 8) ^ 2 * (X + 16) ^ 4 :=
  charpoly_T_of_eta_samples eta_samples

/-- The same characteristic polynomial, basis-free. -/
theorem T_charpoly : T.charpoly = X ^ 3 * (X - 8) ^ 2 * (X + 16) ^ 4 := by
  have := Module.Finite.of_basis cuspBasis
  rw [← LinearMap.charpoly_toMatrix T cuspBasis, charpoly_T]

/-- The Hecke operator at 127 satisfies T(T − 8)(T + 16) = 0 on the actual cusp space. -/
theorem cubic_T : T * (T - 8) * (T + 16) = 0 := by
  apply (LinearMap.toMatrixAlgEquiv cuspBasis).injective
  have hT : LinearMap.toMatrixAlgEquiv cuspBasis T = heckeMatrix.map (Int.castRingHom ℂ) :=
    toMatrix_T_eq
  have h := congrArg (Int.castRingHom ℂ).mapMatrix heckeMatrix_cubic
  rw [map_mul, map_mul, map_sub, map_add, map_ofNat, map_ofNat, hT, map_zero]
  rw [map_mul, map_mul, map_sub, map_add, map_ofNat, map_ofNat, map_zero,
    RingHom.mapMatrix_apply] at h
  exact h

end Paper60.Level63.HeckeAt127
