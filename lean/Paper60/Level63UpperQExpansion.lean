import Paper60.Level63Genus
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
The exact coefficient certificate for the archival canonical quadrics at level 63.
The companion Sage/PARI script generates the data from two independent modular-form engines.
-/

namespace Paper60.Level63.UpperNet

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm BigOperators UpperHalfPlane

/-- Coefficients through degree 32 of the five weight-two canonical coordinates.
The last coordinate is twice the fifth form of the echelon basis. -/
def canonicalJets : Fin 5 → Fin 33 → ℤ :=
  ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 0, -2, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 4, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, -2, 0, 0, -1, 0, 0, -1, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, -4, 0, 0, 2, 0, 0, -2, 0, 0, -4, 0, 0, 5, 0, 0, 4, 0, 0, 0, 0, 0, -2, 0],
    ![0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, -3, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, 1, 0, 0, 4]]

private def productJet (i j : Fin 5) (n : Fin 33) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    canonicalJets i (Fin.ofNat 33 p.1) * canonicalJets j (Fin.ofNat 33 p.2)

/-- The three quadrics, applied coefficientwise to the jet products. -/
def quadricJet (n : Fin 33) : Fin 3 → ℤ :=
  ![productJet 0 2 n - productJet 1 1 n + productJet 1 4 n -
      productJet 2 3 n - productJet 4 4 n,
    productJet 0 3 n - productJet 1 2 n - productJet 2 4 n,
    productJet 0 4 n - productJet 1 3 n - productJet 2 2 n]

set_option maxHeartbeats 0 in
theorem quadricJet_zero : ∀ (n : Fin 33) (i : Fin 3), quadricJet n i = 0 := by
  decide +kernel

theorem canonicalJets_pivots (i j : Fin 5) :
    canonicalJets i ⟨j.val + 1, by omega⟩ =
      if i = j then if i = 4 then 2 else 1 else 0 := by
  have h : ∀ i j : Fin 5, canonicalJets i ⟨j.val + 1, by omega⟩ =
      if i = j then if i = 4 then 2 else 1 else 0 := by decide +kernel
  exact h i j

private noncomputable abbrev Level63GL := (Gamma0 63).map (mapGL ℝ)

theorem weightFour_sturmLength : sturmLength Level63GL 4 = 33 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index]
  have index : (Gamma0 63).index = 96 := by
    rw [show (63 : ℕ) = 3^2*7 by decide, Gamma0_index_mul_of_coprime (by decide),
      Gamma0_prime_power_index 3 (by decide) 2 (by decide), Gamma0_prime_index 7 (by decide)]
    decide
  rw [index]
  decide

private noncomputable def quadricForms (f : Fin 5 → ModularForm Level63GL 2) :
    Fin 3 → ModularForm Level63GL 4 :=
  ![(f 0).mul (f 2) - (f 1).mul (f 1) + (f 1).mul (f 4) -
      (f 2).mul (f 3) - (f 4).mul (f 4),
    (f 0).mul (f 3) - (f 1).mul (f 2) - (f 2).mul (f 4),
    (f 0).mul (f 4) - (f 1).mul (f 3) - (f 2).mul (f 2)]

/-- Any five level-63 forms with the certified jets satisfy all three canonical
quadratic relations. -/
theorem quadricForms_zero (f : Fin 5 → ModularForm Level63GL 2)
    (coef : ∀ (i : Fin 5) (n : Fin 33),
      PowerSeries.coeff n.val (qExpansion Level63GL.strictWidthInfty (f i)) =
        (canonicalJets i n : ℂ)) (i : Fin 3) : quadricForms f i = 0 := by
  have hpos := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Level63GL)
  have hperiod := Level63GL.strictWidthInfty_mem_strictPeriods
  have prodCoeff (i j : Fin 5) (n : Fin 33) :
      PowerSeries.coeff n.val (qExpansion Level63GL.strictWidthInfty ((f i).mul (f j))) =
        (productJet i j n : ℂ) := by
    rw [ModularForm.qExpansion_mul hpos hperiod, PowerSeries.coeff_mul, productJet]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h₁ : p.1 < 33 := by omega
    have h₂ : p.2 < 33 := by omega
    have e₁ : Fin.ofNat 33 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
    have e₂ : Fin.ofNat 33 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
    rw [e₁, e₂, ← coef i, ← coef j]
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [weightFour_sturmLength] at hn
  let k : Fin 33 := ⟨n, hn⟩
  have hq : (quadricJet k i : ℂ) = 0 := by exact_mod_cast quadricJet_zero k i
  let Q := TauCeti.ModularForm.qExpansionLinearMap hpos hperiod (4 : ℤ)
  change PowerSeries.coeff k.val (Q (quadricForms f i)) = PowerSeries.coeff k.val (Q 0)
  rw [map_zero, map_zero]
  have prodQ (a b : Fin 5) : PowerSeries.coeff k.val (Q ((f a).mul (f b))) =
      (productJet a b k : ℂ) := prodCoeff a b k
  fin_cases i
  all_goals
    simp [quadricForms, prodQ]
    push_cast at hq
    simpa [quadricJet] using hq

end Paper60.Level63.UpperNet
