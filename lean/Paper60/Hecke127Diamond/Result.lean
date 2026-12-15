import Paper60.Hecke127Diamond.Matrix
import Paper60.Hecke127Diamond.Operator
import Paper60.Hecke127Diamond.Abstract
import Paper60.Hecke127Diamond.Apply
import Paper60.Hecke127Diamond.Eigenspaces
import Paper60.Hecke127Diamond.Pullback
import Paper60.Hecke127Diamond.HeckeGamma0

/-! # The level-63 diamond from the Hecke operator at 127

Endpoints, all in namespace `Paper60.Level63.Hecke127Diamond`:

* `diamond_as_hecke_square`: 24576(1 − A_D) = A_T²(A_T² − 64) for the integral matrices.
* `D`, `toMatrix_D`, `D_slash`: the diamond operator on the cusp space S of the genus-nine
  curve, with matrix `diamondMatrix` in `cuspBasis`, acting as the weight-two slash by
  `diamondSL` on every cusp form.
* `hecke_square_diamond`: 24576(1 − D) = T²(T² − 64) on S.
* `commute_of_commute_frobenius_sq`, `commute_diamond_of_commute_frobenius_sq`: commutation
  with F² implies commutation with D, given the Hecke relations.
* `diamond_central_of_frobenius`: the same combined with
  `Level63Frobenius.square_fixes_of_charpoly`; every hypothesis on the Frobenius representation
  is an explicit input.
* `isCompl_plusSpace_minusSpace`, `finrank_plusSpace`, `finrank_minusSpace`, `charpoly_Tplus`,
  `charpoly_Tminus`: S splits into the ±1 eigenspaces of D, of dimensions 5 and 4, on which T
  has characteristic polynomials X³(X − 8)² and (X + 16)⁴.
* `plusSpace_eq_range_pullback`, `finrank_S0`: the +1 eigenspace is the pullback of S₂(Γ₀(63)),
  which has dimension five.
* `pullback_T0`, `charpoly_T0`: the pullback intertwines the Hecke operators at 127, and
  T₁₂₇ on S₂(Γ₀(63)) has characteristic polynomial X³(X − 8)². -/
