import Paper60.Level63HeckeAt127
import Paper60.Level63Frobenius
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! The characteristic polynomial of the integral matrix of candidate Hecke coefficients. -/

namespace Paper60.Level63.HeckeAt127

open CanonicalQExpansion UpperHalfPlane Matrix Polynomial
open scoped Matrix ModularForm UpperHalfPlane

/-- Echelon coefficient indices of the actual level-63 cusp forms. -/
def pivot : Fin 9 → Fin 65 := ![1, 2, 3, 4, 5, 7, 8, 10, 14]

/-- The archived normalization permits extracting each coordinate by one Fourier coefficient. -/
theorem coordinate_at_pivot (i j : Fin 9) :
    (qExpansion 1 (coordinate i : ℍ → ℂ)).coeff (pivot j).val = if i = j then 1 else 0 := by
  have hj : ∀ i j : Fin 9, jets i (pivot j) = if i = j then 1 else 0 := by decide +kernel
  rw [← width_one, coordinate_coeff, hj]
  split <;> simp

noncomputable section

private instance : FiniteDimensional ℂ (TauCeti.RiemannSurface.divisorSections etaPoleDivisor ⊤) :=
  Module.finite_of_finrank_pos (by rw [etaPoleDivisor_sections_finrank]; decide)

private instance : FiniteDimensional ℂ S :=
  FiniteDimensional.of_injective etaCuspDivisorSections etaCuspDivisorSections_injective

/-- The nine verified cusp forms constitute a basis of the entire weight-two space. -/
def cuspBasis : Module.Basis (Fin 9) ℂ S := by
  have hi : LinearIndependent ℂ (coordinate : Fin 9 → S) :=
    coordinate_independent.of_comp CuspForm.toModularFormₗ
  apply basisOfLinearIndependentOfCardEqFinrank hi
  have h₁ : 9 ≤ Module.finrank ℂ S := by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  have h₂ := LinearMap.finrank_le_finrank_of_injective etaCuspDivisorSections_injective
  rw [etaPoleDivisor_sections_finrank] at h₂
  change Module.finrank ℂ S ≤ 9 at h₂
  rw [Fintype.card_fin]
  exact le_antisymm h₁ h₂

@[simp] theorem cuspBasis_apply (i : Fin 9) : cuspBasis i = coordinate i := by
  unfold cuspBasis
  apply congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _)

theorem repr_eq_pivot (f : S) (i : Fin 9) :
    cuspBasis.repr f i = (qExpansion 1 (f : ℍ → ℂ)).coeff (pivot i).val := by
  let Q := (TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63))
    Group63.strictWidthInfty_mem_strictPeriods (2 : ℤ)).comp CuspForm.toModularFormₗ
  have hQ (g : S) : (Q g).coeff (pivot i).val =
      (qExpansion 1 (g : ℍ → ℂ)).coeff (pivot i).val := by
    change (qExpansion Group63.strictWidthInfty (g : ℍ → ℂ)).coeff _ = _
    rw [width_one]
  have hb (j : Fin 9) : (Q (cuspBasis j)).coeff (pivot i).val = if j = i then 1 else 0 := by
    rw [hQ, cuspBasis_apply, coordinate_at_pivot]
  have he := congrArg (fun g : S ↦ (Q g).coeff (pivot i).val) (cuspBasis.sum_repr f)
  simp only [map_sum, map_smul, hb, smul_eq_mul, hQ f] at he
  simpa using he

/-- Each genuine Hecke matrix entry reduces to one high eta-basis coefficient. -/
theorem toMatrix_T_apply (i j : Fin 9) :
    LinearMap.toMatrix cuspBasis cuspBasis T i j =
      (qExpansion 1 (coordinate j : ℍ → ℂ)).coeff (127 * (pivot i).val) := by
  have hm : ∀ i : Fin 9, 0 < (pivot i).val ∧ (pivot i).val < 127 := by decide +kernel
  rw [LinearMap.toMatrix_apply, repr_eq_pivot, cuspBasis_apply, coeff_T _ (hm i).1 (hm i).2]

end

/-- The integral matrix obtained by applying the Fourier formula at the nine pivots. -/
def heckeMatrix : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![20,0,0,18,0,18,0,8,0],
  ![0,-16,0,0,-12,0,-10,0,-10],
  ![0,0,0,0,0,0,0,0,0],
  ![-12,0,0,-22,0,-6,0,-8,0],
  ![0,0,0,0,8,0,4,0,4],
  ![-12,0,0,-6,0,-22,0,-8,0],
  ![0,0,0,0,12,0,2,0,18],
  ![-24,0,0,-12,0,-12,0,0,0],
  ![0,0,0,0,-12,0,-2,0,-18]]

private def eigenvectors : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0,1,0,-1,0,0,-1,-1,0],
  ![0,0,-1,0,1,1,0,0,0],
  ![1,0,0,0,0,0,0,0,0],
  ![0,-1,0,-1,0,0,2,0,0],
  ![0,0,-2,0,-2,0,0,0,0],
  ![0,-1,0,-1,0,0,0,2,0],
  ![0,0,3,0,-1,0,0,0,-1],
  ![0,2,0,6,0,0,0,0,0],
  ![0,0,1,0,1,0,0,0,1]]

private def inverseNumerator : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0,0,4,0,0,0,0,0,0],
  ![6,0,0,3,0,3,0,2,0],
  ![0,0,0,0,0,0,1,0,1],
  ![-2,0,0,-1,0,-1,0,0,0],
  ![0,0,0,0,-2,0,-1,0,-1],
  ![0,4,0,0,2,0,2,0,2],
  ![2,0,0,3,0,1,0,1,0],
  ![2,0,0,1,0,3,0,1,0],
  ![0,0,0,0,2,0,0,0,4]]

private def eigenvalues : Fin 9 → ℤ := ![0,0,0,8,8,-16,-16,-16,-16]

private theorem eigenvectors_intertwine :
    heckeMatrix * eigenvectors = eigenvectors * diagonal eigenvalues := by
  have h : ∀ i j, (heckeMatrix * eigenvectors) i j = (eigenvectors * diagonal eigenvalues) i j := by
    decide +kernel
  exact Matrix.ext h

private theorem eigenvectors_det_ne_zero : eigenvectors.det ≠ 0 := by
  have hi : eigenvectors * inverseNumerator = diagonal (fun _ : Fin 9 ↦ (4 : ℤ)) := by
    have h : ∀ i j, (eigenvectors * inverseNumerator) i j = if i = j then 4 else 0 := by
      decide +kernel
    exact Matrix.ext fun i j ↦ by simpa [diagonal_apply] using h i j
  intro h
  have hd := congrArg Matrix.det hi
  rw [det_mul, h, zero_mul, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
  norm_num at hd

/-- Exact diagonalization of the integral Fourier coefficient matrix. -/
theorem heckeMatrix_charpoly :
    heckeMatrix.charpoly = X ^ 3 * (X - 8) ^ 2 * (X + 16) ^ 4 := by
  rw [charpoly_eq_of_mul_eq_mul eigenvectors_det_ne_zero eigenvectors_intertwine, charpoly_diagonal]
  simp [Fin.prod_univ_succ, eigenvalues]
  ring

/-- The quadratic determinant from the prime-127 Hecke matrix is exactly the
polynomial entering the Frobenius spectral certificate. -/
theorem heckeMatrix_quadratic_det :
    (((X : ℤ[X]) ^ 2 + C 127) • (1 : Matrix (Fin 9) (Fin 9) ℤ[X]) -
      (X : ℤ[X]) • heckeMatrix.map (C : ℤ →+* ℤ[X])).det =
        Level63Frobenius.frobeniusPolynomial := by
  let R := ℤ[X]
  let A := heckeMatrix.map (C : ℤ →+* R)
  let P := eigenvectors.map (C : ℤ →+* R)
  let D := (diagonal eigenvalues).map (C : ℤ →+* R)
  let K (M : Matrix (Fin 9) (Fin 9) R) := ((X : R) ^ 2 + C 127) • 1 - (X : R) • M
  have hAP : A * P = P * D := by
    simpa [A, P, D] using congrArg (C : ℤ →+* R).mapMatrix eigenvectors_intertwine
  have hK : K A * P = P * K D := by
    dsimp [K]
    rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      one_mul, mul_one, hAP]
  have hP : P.det ≠ 0 := by
    rw [show P.det = C eigenvectors.det from ((C : ℤ →+* R).map_det _).symm]
    exact fun h ↦ eigenvectors_det_ne_zero (C_injective (h.trans C_0.symm))
  have hdet := congrArg Matrix.det hK
  rw [det_mul, det_mul, mul_comm P.det] at hdet
  change (K A).det = _
  rw [mul_right_cancel₀ hP hdet]
  have hdiag : K D = diagonal (fun i ↦ X ^ 2 - C (eigenvalues i) * X + C 127) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [K, D]
      ring
    · simp [K, D, h]
  rw [hdiag, det_diagonal]
  change _ = (X ^ 2 - C 8 * X + C 127 : ℤ[X]) ^ 2 *
    (X ^ 2 - C 0 * X + C 127) ^ 3 * (X ^ 2 - C (-16) * X + C 127) ^ 4
  simp [Fin.prod_univ_succ, eigenvalues]
  ring

end Paper60.Level63.HeckeAt127
