import L82Level60
import L82ApplyGeneric

/-! # Lemma 8.2(a) for X_Δ(60), Δ = ⟨−1, 43, 11⟩, Δ' = (ℤ/60)ˣ (Worker 2)

`powerSeparates_60` (Frobenius at 13 separates ⟨13⟩) and Worker 1's bridge give
`CrossVanishes R ⊤`; with genus X₀(60) = 7 (`Paper60.X0Batch.Ramified60.base_genus`), `Forget.lemma82a` gives the
descent conclusion. -/

set_option autoImplicit false

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget

local notation "Qb" => AlgebraicClosure ℚ

/-- **Lemma 8.2(a) hypothesis at level 60.** -/
theorem crossVanishes_60 (κ : CyclotomicField 60 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 60 Paper60.X0Batch.Ramified60.Da κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_top_of_powerSeparates Paper60.X0Batch.Ramified60.neg_one_mem_Da Paper60.X0Batch.Ramified60.Da_index
    Paper60.OpusFour.Row29.d13_not_mem_Da powerSeparates_60 κ R

/-- **Lemma 8.2 for X_Δ(60), Δ = ⟨−1, 43, 11⟩, Δ' = (ℤ/60)ˣ.** -/
theorem lemma82_60 (κ : CyclotomicField 60 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 60 Paper60.X0Batch.Ramified60.Da κ)
    (S : RationalCurve 60 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : Paper60.X0Batch.Ramified60.Da ≤ ⊤) R S ι :=
  lemma82_top_of_powerSeparates Paper60.X0Batch.Ramified60.neg_one_mem_Da Paper60.X0Batch.Ramified60.Da_index
    Paper60.OpusFour.Row29.d13_not_mem_Da powerSeparates_60 (by rw [Paper60.X0Batch.Ramified60.base_genus]; norm_num) κ R S ι

end Paper60.Lemma82

#print axioms Paper60.Lemma82.crossVanishes_60
#print axioms Paper60.Lemma82.lemma82_60
