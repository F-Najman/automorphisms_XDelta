import Paper60.Level63Genus
import Paper60.Level63CanonicalGenerators
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! The 21 exceptional-curve equations as weight-four relations at level 63. -/
namespace Paper60.Level63.CanonicalQExpansion
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm UpperHalfPlane CanonicalGenerators
open scoped MatrixGroups ModularForm BigOperators UpperHalfPlane

noncomputable abbrev Group63 := (gammaDelta 63 delta63).map (mapGL ℝ)

theorem weightFour_sturmLength : sturmLength Group63 4 = 65 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, gammaDelta63_index]
  decide

/-- The release's echelon weight-two coordinates through the weight-four Sturm bound. -/
def jets : Fin 9 → Fin 65 → ℤ := ![
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -5, 0, 0, 4, 0, 0, -9, 0, 0, 7, 0, 0, 7, 0, 0, -2, 0, 0, 12, 0, 0, 6, 0, 0, -6, 0, 0, -6, 0, 0, -9, 0, 0, -5, 0, 0, 4, 0, 0, -18, 0, 0, 15, 0, 0, -8, 0, 0, 18],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -5, 0, 0, 3, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, -2, 0, 0, -1, 0, 0, -1, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 4, 0, 0, -1, 0, 0, -2, 0, 0, 1, 0, 0, -2, 0, 0, -1, 0, 0, -6, 0, 0, -1, 0, 0, 4, 0, 0, 2, 0, 0, -1, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -4, 0, 0, 2, 0, 0, -7, 0, 0, 6, 0, 0, 7, 0, 0, -1, 0, 0, 6, 0, 0, 3, 0, 0, -3, 0, 0, -3, 0, 0, -10, 0, 0, -6, 0, 0, 2, 0, 0, -9, 0, 0, 14, 0, 0, -4, 0, 0, 12],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, -3, 0, 0, -1, 0, 0, -2, 0, 0, -6, 0, 0, 4, 0, 0, -3, 0, 0, 2, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 2, 0, 0, -8, 0, 0, 6, 0, 0, 5, 0, 0, -1, 0, 0, 6, 0, 0, -1, 0, 0, -3, 0, 0, -1, 0, 0, -5, 0, 0, -6, 0, 0, 2, 0, 0, -9, 0, 0, 13, 0, 0, -4, 0, 0, 13],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, -1, 0, 0, -4, 0, 0, 4, 0, 0, -4, 0, 0, 4, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 2, 0, 0, -5, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, -3, 0, 0, -1, 0, 0, -3, 0, 0, -3, 0, 0, 1, 0, 0, -4, 0, 0, 7, 0, 0, -1, 0, 0, 7],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -4, 0, 0, 5, 0, 0, -4, 0, 0, 4, 0, 0, 1, 0, 0]]

def prodJet (i j : Fin 9) (n : Fin 65) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val, jets i (Fin.ofNat 65 p.1) * jets j (Fin.ofNat 65 p.2)

private def term (q : Fin 21) (n : Fin 65) (i j : Fin 9) : ℤ :=
  if quadrics q i j = 0 then 0 else quadrics q i j * prodJet i j n

private theorem term_eq (q n i j) : term q n i j = quadrics q i j * prodJet i j n := by
  by_cases h : quadrics q i j = 0 <;> simp [term,h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem coefficient_zero : ∀ (q : Fin 21) (n : Fin 65), ∑ i, ∑ j, term q n i j = 0 := by
  decide +kernel

noncomputable def relation (f : Fin 9 → ModularForm Group63 2) (q : Fin 21) :
    ModularForm Group63 4 :=
  ∑ i, ∑ j, (quadrics q i j : ℂ) • (f i).mul (f j)

/-- Actual weight-two forms with the given Fourier coefficients satisfy all 21 equations. -/
theorem relations_zero (f : Fin 9 → ModularForm Group63 2)
    (coef : ∀ i (n : Fin 65), PowerSeries.coeff n.val
      (qExpansion Group63.strictWidthInfty (f i)) = (jets i n : ℂ)) (q : Fin 21) :
    relation f q = 0 := by
  have hpos := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63)
  have hperiod := Group63.strictWidthInfty_mem_strictPeriods
  have prodCoeff (i j : Fin 9) (n : Fin 65) :
      PowerSeries.coeff n.val (qExpansion Group63.strictWidthInfty ((f i).mul (f j))) =
        (prodJet i j n : ℂ) := by
    rw [ModularForm.qExpansion_mul hpos hperiod, PowerSeries.coeff_mul, prodJet]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h₁ : p.1 < 65 := by omega
    have h₂ : p.2 < 65 := by omega
    have e₁ : Fin.ofNat 65 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
    have e₂ : Fin.ofNat 65 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
    rw [e₁, e₂, ← coef i, ← coef j]
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [weightFour_sturmLength] at hn
  let k : Fin 65 := ⟨n, hn⟩
  let Q := TauCeti.ModularForm.qExpansionLinearMap hpos hperiod (4 : ℤ)
  change PowerSeries.coeff k.val (Q (relation f q)) = PowerSeries.coeff k.val (Q 0)
  rw [map_zero, map_zero]
  have prodQ (a b : Fin 9) : PowerSeries.coeff k.val (Q ((f a).mul (f b))) =
      (prodJet a b k : ℂ) := prodCoeff a b k
  have h := coefficient_zero q k
  simp only [term_eq] at h
  have H := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at H
  simpa [relation, map_sum, map_smul, prodQ] using H

end Paper60.Level63.CanonicalQExpansion
