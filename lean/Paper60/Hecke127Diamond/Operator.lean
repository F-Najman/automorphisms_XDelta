import Paper60.Hecke127Work.Result
import Paper60.Hecke127Diamond.Matrix
import Paper60.Level63DeckCentral

/-! # The level-63 diamond operator as a polynomial in the Hecke operator at 127

`D` is the endomorphism of the nine-dimensional cusp space `S` whose matrix in `cuspBasis` is
`CanonicalOrbit.diamondMatrix`. It is the weight-two slash action of `DeckCentral.diamondSL`, an
element of Γ₀(63) outside Γ_Δ₆₃. With the matrix of `T` from `Paper60.Hecke127Work.Result`,
the integral certificate `diamond_as_hecke_square` gives 24576(1 − D) = T²(T² − 64). -/

namespace Paper60.Level63.Hecke127Diamond

open HeckeAt127 CanonicalOrbit DeckCentral CanonicalQExpansion UpperHalfPlane
open scoped ModularForm UpperHalfPlane

noncomputable section

/-- The nontrivial diamond operator on the actual cusp space, defined by its matrix. -/
def D : Module.End ℂ S := (LinearMap.toMatrixAlgEquiv cuspBasis).symm diamondMatrix

theorem toMatrix_D : LinearMap.toMatrix cuspBasis cuspBasis D = diamondMatrix :=
  (LinearMap.toMatrixAlgEquiv cuspBasis).apply_symm_apply diamondMatrix

theorem D_cuspBasis (j : Fin 9) : D (cuspBasis j) = ∑ i, diamondMatrix i j • cuspBasis i := by
  conv_lhs => rw [← cuspBasis.sum_repr (D (cuspBasis j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.toMatrix_apply, toMatrix_D]

/-- Coercion of cusp forms to functions, as a linear map. -/
private def coeLM : S →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f
  map_add' f g := by simp
  map_smul' c f := by simp

/-- The weight-two slash action of `diamondSL`, as a linear map on cusp forms. -/
private def slashLM : S →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := (f : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL
  map_add' f g := by simp [SlashAction.add_slash]
  map_smul' c f := by simp

/-- The finite identity `diamond_basis_integral` of `Level63DeckCentral` is private, so it
is rechecked here. -/
private theorem diamond_basis_integral' : ∀ j k : Fin 9,
    ∑ i, diamondIntegral i j * basisNumerator i k = basisNumerator j k * candSign k := by
  decide +kernel

private theorem coeLM_coordinate (i : Fin 9) : coeLM (coordinate i) =
    ∑ k, ((basisDenominator : ℂ)⁻¹ * basisNumerator i k) • (candidate k : ℍ → ℂ) := by
  rw [coordinate, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_smul]
  rfl

/-- The slash action of `diamondSL` on the nine coordinate forms, by columns of the integral
diamond matrix. -/
theorem coordinate_slash (j : Fin 9) :
    (coordinate j : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL =
      ∑ i, (diamondIntegral i j : ℂ) • (coordinate i : ℍ → ℂ) := by
  change slashLM (coordinate j) = ∑ i, (diamondIntegral i j : ℂ) • coeLM (coordinate i)
  have lhs : slashLM (coordinate j) =
      ∑ k, ((basisDenominator : ℂ)⁻¹ * (basisNumerator j k * candSign k)) •
        (candidate k : ℍ → ℂ) := by
    rw [coordinate, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_smul]
    change (_ * _) • ((candidate k : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL) = _
    rw [candidate_slash, smul_smul, mul_assoc]
  have rhs : ∑ i, (diamondIntegral i j : ℂ) • coeLM (coordinate i) =
      ∑ k, (∑ i, (diamondIntegral i j : ℂ) * ((basisDenominator : ℂ)⁻¹ * basisNumerator i k)) •
        (candidate k : ℍ → ℂ) := by
    simp only [coeLM_coordinate, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have h := congrArg (Int.cast : ℤ → ℂ) (diamond_basis_integral' j k)
  push_cast at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `D` is the weight-two slash action of `diamondSL` on every cusp form. -/
theorem D_slash (f : S) : (D f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL := by
  have h : coeLM ∘ₗ D = slashLM := by
    refine cuspBasis.ext fun j ↦ ?_
    rw [LinearMap.comp_apply, D_cuspBasis, map_sum]
    change _ = (cuspBasis j : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL
    rw [cuspBasis_apply, coordinate_slash]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, cuspBasis_apply]
    simp [diamondMatrix, coeLM]
  exact LinearMap.congr_fun h f

/-- The diamond is determined by the square of the Hecke operator at 127. -/
theorem hecke_square_diamond : (24576 : ℂ) • (1 - D) = T ^ 2 * (T ^ 2 - 64) := by
  apply (LinearMap.toMatrixAlgEquiv cuspBasis).injective
  have hT : LinearMap.toMatrixAlgEquiv cuspBasis T = heckeMatrix.map (Int.castRingHom ℂ) :=
    toMatrix_T_eq
  have hD : LinearMap.toMatrixAlgEquiv cuspBasis D = diamondMatrix := toMatrix_D
  have h := congrArg (Int.castRingHom ℂ).mapMatrix diamond_as_hecke_square
  rw [map_zsmul, map_sub, map_one, map_mul, map_sub, map_mul, map_zsmul, map_one,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Int.smul_one_eq_cast, Int.cast_ofNat,
    ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat] at h
  rw [map_smul, map_sub, map_one, hD, map_mul, map_sub, map_pow, map_ofNat, hT, pow_two]
  exact h

end
end Paper60.Level63.Hecke127Diamond
