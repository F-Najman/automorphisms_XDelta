import Paper60.Row40.Net
import Paper60.Row40.FormsModular
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The three quadratic relations as analytic identities -/

namespace Paper60.Row40
open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem width_one : G40.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem sturm40 : sturmLength G40 4 = 49 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, NearHurwitzWork.L40b.H_index]
  decide

abbrev MF := ModularForm G40 2
abbrev MF4 := ModularForm G40 4
def HasJets (g : Fin 5 → MF) : Prop :=
  ∀ i (n : Fin 49), PowerSeries.coeff n.val
    (qExpansion G40.strictWidthInfty (g i)) = (jet i n : ℂ)

def prodJet (i j : Fin 5) (n : Fin 49) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    jet i (Fin.ofNat 49 p.1) * jet j (Fin.ofNat 49 p.2)

def Q4 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G40))
    G40.strictWidthInfty_mem_strictPeriods (4 : ℤ)

theorem coeff_prod {f : Fin 5 → MF} (hf : HasJets f) (i j : Fin 5) (n : Fin 49) :
    PowerSeries.coeff n.val (Q4 ((f i).mul (f j))) = (prodJet i j n : ℂ) := by
  change PowerSeries.coeff n.val (qExpansion G40.strictWidthInfty ((f i).mul (f j))) = _
  rw [ModularForm.qExpansion_mul
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G40))
    G40.strictWidthInfty_mem_strictPeriods, PowerSeries.coeff_mul, prodJet]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h₁ : p.1 < 49 := by omega
  have h₂ : p.2 < 49 := by omega
  have e₁ : Fin.ofNat 49 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
  have e₂ : Fin.ofNat 49 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
  rw [e₁, e₂, ← hf i, ← hf j]

def rel {A : Type*} [AddCommGroup A] (p : Fin 5 → Fin 5 → A) : Fin 3 → A :=
  ![p 0 0 + 4 • p 1 1 - p 2 2,
    2 • p 1 1 - 2 • p 3 4,
    p 0 0 + 6 • p 1 1 - p 3 3 - 5 • p 4 4]

end
end Paper60.Row40
