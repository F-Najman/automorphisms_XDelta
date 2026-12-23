import L82Level96
import L82ApplyGeneric

/-! # Lemma 8.2(a) for X_Δ(96), Δ = ⟨−1, 43, 95⟩, Δ' = (ℤ/96)ˣ (Worker 2)

`powerSeparates_96` (Frobenius at 5 separates ⟨7⟩) and Worker 1's bridge give `CrossVanishes R ⊤`;
with genus X₀(96) = 9 (`Row96Hecke.base_genus`), `Forget.lemma82a` gives the descent conclusion. -/

set_option autoImplicit false

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget

local notation "Qb" => AlgebraicClosure ℚ

theorem d7_not_mem_Da96 : Paper60.Row96Hecke.d7 ∉ Paper60.Row96Hecke.Da :=
  Paper60.Row96Hecke.seven_not_mem_Da_five_mem_Da.1

/-- **Lemma 8.2(a) hypothesis at level 96.** -/
theorem crossVanishes_96 (κ : CyclotomicField 96 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 96 Paper60.Row96Hecke.Da κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_top_of_powerSeparates Paper60.NearHurwitzWork.L96.neg_one_mem_D96
    Paper60.NearHurwitzWork.L96.D96_index d7_not_mem_Da96 powerSeparates_96 κ R

/-- **Lemma 8.2 for X_Δ(96), Δ = ⟨−1, 43, 95⟩, Δ' = (ℤ/96)ˣ.** -/
theorem lemma82_96 (κ : CyclotomicField 96 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 96 Paper60.Row96Hecke.Da κ) (S : RationalCurve 96 ⊤ κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : Paper60.Row96Hecke.Da ≤ ⊤) R S ι :=
  lemma82_top_of_powerSeparates Paper60.NearHurwitzWork.L96.neg_one_mem_D96
    Paper60.NearHurwitzWork.L96.D96_index d7_not_mem_Da96 powerSeparates_96
    (by rw [show Analytic.genus (gammaDelta 96 ⊤) = 9 from Paper60.Row96Hecke.base_genus]; norm_num)
    κ R S ι

end Paper60.Lemma82

#print axioms Paper60.Lemma82.d7_not_mem_Da96
#print axioms Paper60.Lemma82.crossVanishes_96
#print axioms Paper60.Lemma82.lemma82_96
