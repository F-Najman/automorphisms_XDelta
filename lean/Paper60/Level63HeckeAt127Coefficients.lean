import Paper60.Level63HeckeAt127Matrix

/-! The Fourier coefficients required for the prime-127 Hecke calculation. -/

namespace Paper60.Level63.HeckeAt127

open CanonicalQExpansion UpperHalfPlane Matrix Polynomial
open scoped Matrix ModularForm UpperHalfPlane

/-- The eta coefficients at 127 times the nine echelon indices. -/
def etaSamples : Fin 7 → Fin 9 → ℤ := ![
  ![4,-4,0,4,8,4,4,-24,-4],
  ![0,8,0,0,-16,0,-8,0,8],
  ![4,-4,0,4,8,4,4,-24,-4],
  ![0,0,0,0,0,0,-16,0,16],
  ![0,-16,0,0,0,0,0,0,0],
  ![-16,0,0,16,0,16,48,0,-48],
  ![-16,48,0,-80,0,112,0,0,0]]

/-- The nine Fourier indices needed at the prime 127. -/
def sampleIndex (i : Fin 9) : ℕ := 127 * (pivot i).val

private def candidateSamples (k j : Fin 9) : ℤ :=
  if h : k.val < 7 then etaSamples ⟨k, h⟩ j
  else if sampleIndex j % 3 = k.val - 7 then etaSamples 0 j else 0

private theorem samples_to_matrix : ∀ i j : Fin 9,
    ∑ k, basisNumerator j k * candidateSamples k i = basisDenominator * heckeMatrix i j := by
  decide +kernel

noncomputable section

private theorem candidate_coeff (hη : ∀ k j,
    (qExpansion 1 (etaCuspForm k : ℍ → ℂ)).coeff (sampleIndex j) = (etaSamples k j : ℂ))
    (i j : Fin 9) :
    (qExpansion 1 (candidate i : ℍ → ℂ)).coeff (sampleIndex j) = (candidateSamples i j : ℂ) := by
  unfold candidate candidateSamples
  by_cases h : i.val < 7
  · simp only [dite_eq_left h]
    exact hη _ _
  · simp only [dite_eq_right h]
    rw [residueCuspForm_qExpansion_coeff, hη]
    have hi : i.val - 7 < 3 := by omega
    have hr : ((sampleIndex j : ZMod 3) = ((i.val - 7 : ℕ) : ZMod 3)) ↔
        sampleIndex j % 3 = i.val - 7 := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi]
    simp [hr]

/-- The 63 high eta coefficients determine the matrix of the actual Hecke operator. -/
theorem toMatrix_T_of_eta_samples (hη : ∀ k j,
    (qExpansion 1 (etaCuspForm k : ℍ → ℂ)).coeff (sampleIndex j) = (etaSamples k j : ℂ)) :
    LinearMap.toMatrix cuspBasis cuspBasis T = heckeMatrix.map (Int.castRingHom ℂ) := by
  ext i j
  rw [toMatrix_T_apply]
  let Q := (TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63))
    Group63.strictWidthInfty_mem_strictPeriods (2 : ℤ)).comp CuspForm.toModularFormₗ
  have hc k : (Q (candidate k)).coeff (sampleIndex i) = (candidateSamples k i : ℂ) := by
    change (qExpansion Group63.strictWidthInfty (candidate k : ℍ → ℂ)).coeff (sampleIndex i) = _
    rw [width_one]
    exact candidate_coeff hη k i
  have hj : (Q (coordinate j)).coeff (sampleIndex i) = (heckeMatrix i j : ℂ) := by
    have he := congrArg (Int.cast : ℤ → ℂ) (samples_to_matrix i j)
    push_cast at he
    simp [coordinate, map_sum, map_smul, hc, he, basisDenominator]
  change (qExpansion 1 (coordinate j : ℍ → ℂ)).coeff (sampleIndex i) = (heckeMatrix i j : ℂ)
  rw [← width_one]
  exact hj

/-- Once the stated eta coefficients are established, the characteristic polynomial
is the one occurring in the archived Frobenius calculation. -/
theorem charpoly_T_of_eta_samples (hη : ∀ k j,
    (qExpansion 1 (etaCuspForm k : ℍ → ℂ)).coeff (sampleIndex j) = (etaSamples k j : ℂ)) :
    (LinearMap.toMatrix cuspBasis cuspBasis T).charpoly = X ^ 3 * (X - 8) ^ 2 * (X + 16) ^ 4 := by
  rw [toMatrix_T_of_eta_samples hη, Matrix.charpoly_map, heckeMatrix_charpoly]
  simp

end
end Paper60.Level63.HeckeAt127
