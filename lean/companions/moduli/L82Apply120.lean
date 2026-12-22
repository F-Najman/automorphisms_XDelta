import L82Level120
import L82ApplyGeneric

/-! # Lemma 8.2(a) for X_Δ(120), Δ = ⟨−1, 7, 71, 61⟩, Δ' = (ℤ/120)ˣ (Worker 2)

`powerSeparates_120` (Frobenius at 13 separates ⟨13⟩) and Worker 1's bridge give
`CrossVanishes R ⊤`; with genus X₀(120) = 17 (`Paper60.OpusFour.Unramified120.base_genus`), `Forget.lemma82a` gives the
descent conclusion. -/

set_option autoImplicit false

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget

local notation "Qb" => AlgebraicClosure ℚ

/-- **Lemma 8.2(a) hypothesis at level 120.** -/
theorem crossVanishes_120 (κ : CyclotomicField 120 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 120 Paper60.OpusFour.Unramified120.Da κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_top_of_powerSeparates Paper60.OpusFour.Unramified120.neg_one_mem_Da Paper60.OpusFour.Unramified120.Da_index
    Paper60.OpusFour.Row38.d13_not_mem_Da powerSeparates_120 κ R

/-- **Lemma 8.2 for X_Δ(120), Δ = ⟨−1, 7, 71, 61⟩, Δ' = (ℤ/120)ˣ.** -/
theorem lemma82_120 (κ : CyclotomicField 120 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 120 Paper60.OpusFour.Unramified120.Da κ)
    (S : RationalCurve 120 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : Paper60.OpusFour.Unramified120.Da ≤ ⊤) R S ι :=
  lemma82_top_of_powerSeparates Paper60.OpusFour.Unramified120.neg_one_mem_Da Paper60.OpusFour.Unramified120.Da_index
    Paper60.OpusFour.Row38.d13_not_mem_Da powerSeparates_120 (by rw [Paper60.OpusFour.Unramified120.base_genus]; norm_num) κ R S ι

end Paper60.Lemma82

#print axioms Paper60.Lemma82.crossVanishes_120
#print axioms Paper60.Lemma82.lemma82_120
