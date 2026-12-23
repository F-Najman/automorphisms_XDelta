import L82Level72b
import L82ApplyGeneric
import Paper60.X0Aut.Level72

/-! # Lemma 8.2(a) for X_Δ(72), Δ = ⟨−1, 23, 53⟩, Δ' = (ℤ/72)ˣ (Worker 2)

`powerSeparates_72_23_53` (Frobenius at 37 separates ⟨37⟩) and Worker 1's bridge give
`CrossVanishes R ⊤`; with genus X₀(72) = 5 (`X0Aut.X0_72_full_aut.1`), `Forget.lemma82a` gives the
descent conclusion. -/

set_option autoImplicit false

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget

local notation "Qb" => AlgebraicClosure ℚ

/-- **Lemma 8.2(a) hypothesis at level 72, Δ = ⟨−1, 23, 53⟩.** -/
theorem crossVanishes_72_23_53 (κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 72 Paper60.Table1Row33.L72b.Da κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_top_of_powerSeparates Paper60.Table1Row33.L72b.neg_one_mem_Da
    Paper60.Table1Row33.L72b.Da_index Paper60.Table1Row33.d37_not_mem_Da powerSeparates_72_23_53 κ R

/-- **Lemma 8.2 for X_Δ(72), Δ = ⟨−1, 23, 53⟩, Δ' = (ℤ/72)ˣ.** -/
theorem lemma82_72_23_53 (κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 72 Paper60.Table1Row33.L72b.Da κ) (S : RationalCurve 72 ⊤ κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : Paper60.Table1Row33.L72b.Da ≤ ⊤) R S ι :=
  lemma82_top_of_powerSeparates Paper60.Table1Row33.L72b.neg_one_mem_Da
    Paper60.Table1Row33.L72b.Da_index Paper60.Table1Row33.d37_not_mem_Da powerSeparates_72_23_53
    (by rw [Paper60.X0Aut.X0_72_full_aut.1]; norm_num) κ R S ι

end Paper60.Lemma82

#print axioms Paper60.Lemma82.crossVanishes_72_23_53
#print axioms Paper60.Lemma82.lemma82_72_23_53
