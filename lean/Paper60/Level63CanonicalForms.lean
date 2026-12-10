import Paper60.Level63BasisChange
import Paper60.Level63CanonicalCoordinates
import Paper60.Level63EtaTranslation
import Paper60.EtaEulerJetCheck

/-! Echelon coordinates for the exceptional level-63 curve, as weight-two cusp forms.
The eighth and ninth rows before normalization are Fourier projections of the first eta quotient. -/

namespace Paper60.Level63.CanonicalQExpansion
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

def candidate (i : Fin 9) : CuspForm Group63 2 :=
  if h : i.val < 7 then etaCuspForm ⟨i.val, h⟩
  else residueCuspForm ((i.val - 7 : ℕ) : ZMod 3) (etaCuspForm 0)

def coordinate (i : Fin 9) : CuspForm Group63 2 :=
  (basisDenominator : ℂ)⁻¹ • ∑ k, (basisNumerator i k : ℂ) • candidate k

theorem width_one : Group63.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

private theorem candidate_coeff_of_eta_coeff
    (eta : ∀ i (n : Fin 65), PowerSeries.coeff n.val (qExpansion 1 (etaCuspForm i : ℍ → ℂ)) =
      (etaJets i n : ℂ)) (i : Fin 9) (n : Fin 65) :
    PowerSeries.coeff n.val (qExpansion 1 (candidate i : ℍ → ℂ)) = (candidateJets i n : ℂ) := by
  unfold candidate candidateJets
  by_cases h : i.val < 7
  · simp only [dite_eq_left h]
    exact eta _ _
  · simp only [dite_eq_right h]
    rw [residueCuspForm_qExpansion_coeff, eta]
    have hi : i.val - 7 < 3 := by omega
    have hr : ((n.val : ZMod 3) = ((i.val - 7 : ℕ) : ZMod 3)) ↔ n.val % 3 = i.val - 7 := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi]
    simp [hr]

private theorem coordinate_coeff_of_eta_coeff
    (eta : ∀ i (n : Fin 65), PowerSeries.coeff n.val (qExpansion 1 (etaCuspForm i : ℍ → ℂ)) =
      (etaJets i n : ℂ)) (i : Fin 9) (n : Fin 65) :
    PowerSeries.coeff n.val (qExpansion Group63.strictWidthInfty (coordinate i : ℍ → ℂ)) =
      (jets i n : ℂ) := by
  let L := (TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63))
    Group63.strictWidthInfty_mem_strictPeriods (2 : ℤ)).comp CuspForm.toModularFormₗ
  have hc k : PowerSeries.coeff n.val (L (candidate k)) = (candidateJets k n : ℂ) := by
    change PowerSeries.coeff n.val (qExpansion Group63.strictWidthInfty (candidate k : ℍ → ℂ)) = _
    rw [width_one]
    exact candidate_coeff_of_eta_coeff eta k n
  change PowerSeries.coeff n.val (L (coordinate i)) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (basis_change_jets i n)
  push_cast at he
  simp [coordinate, map_sum, map_smul, hc, he, basisDenominator]

/-- These nine actual cusp forms have the manuscript's normalized Fourier coordinates. -/
theorem coordinate_coeff (i : Fin 9) (n : Fin 65) :
    PowerSeries.coeff n.val (qExpansion Group63.strictWidthInfty (coordinate i : ℍ → ℂ)) =
      (jets i n : ℂ) :=
  coordinate_coeff_of_eta_coeff etaCuspForm_coeff_table i n

abbrev coordinateForm (i : Fin 9) : ModularForm Group63 2 := CuspForm.toModularFormₗ (coordinate i)

theorem coordinate_independent : LinearIndependent ℂ coordinateForm :=
  independent coordinateForm coordinate_coeff

theorem coordinate_relations (q : Fin 21) : relation coordinateForm q = 0 :=
  relations_zero coordinateForm coordinate_coeff q

theorem coordinate_values_onCone (τ : ℍ) : CanonicalGenerators.onCone (fun i => coordinate i τ) :=
  values_onCone coordinateForm coordinate_coeff τ

/-- The second echelon coordinate is itself a nowhere-vanishing eta quotient on ℍ. -/
theorem coordinate_one_eq_eta : coordinate 1 = etaCuspForm 4 := by
  have row : ∀ i : Fin 9, basisNumerator 1 i = if i = 4 then 12 else 0 := by decide
  have he : candidate 4 = etaCuspForm 4 := rfl
  simp [coordinate, row, apply_ite, ite_smul, basisDenominator, he, smul_smul]

end
end Paper60.Level63.CanonicalQExpansion
