import Paper60.Row33.Net
import Paper60.Row33.FormsModular
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The three quadratic relations as analytic identities -/

namespace Paper60.Row33
open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem width_one : G33.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem sturm33 : sturmLength G33 12 = 97 := by
  have hi := index_gamma0_33
  unfold G33
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, gammaDelta,
    Subgroup.index_map_subtype, D.index_comap_of_surjective
      (show Function.Surjective (gamma0UnitMap 33) from Gamma0Map_toHomUnits_surjective (N := 33)),
    index_D, hi]
  decide

abbrev MF := ModularForm G33 6
abbrev MF12 := ModularForm G33 12
def HasJets (g : Fin 5 → MF) : Prop :=
  ∀ i (n : Fin 97), PowerSeries.coeff n.val
    (qExpansion G33.strictWidthInfty (g i)) = (jet i n : ℂ)

def prodJet (i j : Fin 5) (n : Fin 97) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    jet i (Fin.ofNat 97 p.1) * jet j (Fin.ofNat 97 p.2)

def Q12 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G33))
    G33.strictWidthInfty_mem_strictPeriods (12 : ℤ)

theorem coeff_prod {f : Fin 5 → MF} (hf : HasJets f) (i j : Fin 5) (n : Fin 97) :
    PowerSeries.coeff n.val (Q12 ((f i).mul (f j))) = (prodJet i j n : ℂ) := by
  change PowerSeries.coeff n.val (qExpansion G33.strictWidthInfty ((f i).mul (f j))) = _
  rw [ModularForm.qExpansion_mul
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G33))
    G33.strictWidthInfty_mem_strictPeriods, PowerSeries.coeff_mul, prodJet]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h₁ : p.1 < 97 := by omega
  have h₂ : p.2 < 97 := by omega
  have e₁ : Fin.ofNat 97 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
  have e₂ : Fin.ofNat 97 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
  rw [e₁, e₂, ← hf i, ← hf j]

def rel {A : Type*} [AddCommGroup A] (p : Fin 5 → Fin 5 → A) : Fin 3 → A :=
  ![p 0 0 + 4 • p 0 1 - 12 • p 1 2 - 9 • p 2 2 - p 3 3 + 10 • p 3 4 + 8 • p 4 4,
    2 • p 0 2 + 4 • p 1 2 + 3 • p 2 2 - 2 • p 3 4 - p 4 4,
    2 • p 1 1 + 4 • p 1 2 + 3 • p 2 2 - 2 • p 3 4 - p 4 4]

end
end Paper60.Row33
