import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm

/-! # Finite facts about `Perm (Fin 5)` (checked by `decide +kernel`) -/

namespace Paper60.Perm5

open Equiv

abbrev P5 := Equiv.Perm (Fin 5)

/-- the 3-cycle on `{0,1,2}` -/
def c3 : P5 := swap 0 1 * swap 1 2
/-- two commuting double transpositions -/
def v1 : P5 := swap 0 1 * swap 2 3
def v2 : P5 := swap 0 2 * swap 1 3
/-- a 4-cycle on `{0,1,2,4}` (fixing `3`) -/
def q4 : P5 := swap 0 1 * swap 1 2 * swap 2 4

/-- number of moved points -/
def nmov (σ : P5) : ℕ := (Finset.univ.filter fun i ↦ σ i ≠ i).card

/-- transposition -/
def IsT (σ : P5) : Prop := σ * σ = 1 ∧ nmov σ = 2
/-- double transposition -/
def IsD (σ : P5) : Prop := σ * σ = 1 ∧ nmov σ = 4

instance (σ : P5) : Decidable (IsT σ) := inferInstanceAs (Decidable (_ ∧ _))
instance (σ : P5) : Decidable (IsD σ) := inferInstanceAs (Decidable (_ ∧ _))

theorem classify : ∀ σ : P5, σ ≠ 1 → IsT σ ∨ IsD σ ∨ σ ^ 3 = 1 ∨ IsD (σ ^ 2) ∨
    ((σ ^ 2) ^ 3 = 1 ∧ σ ^ 2 ≠ 1) ∨ σ ^ 5 = 1 := by
  decide +kernel

theorem exists_comm_three : ∀ σ : P5, IsT σ → ∃ ρ : P5, ρ ^ 3 = 1 ∧ ρ ≠ 1 ∧ σ * ρ = ρ * σ := by
  decide +kernel

theorem conj_v1 : ∀ σ : P5, IsD σ → ∃ τ : P5, τ * σ * τ⁻¹ = v1 := by
  decide +kernel

theorem conj_c3 : ∀ σ : P5, σ ^ 3 = 1 → σ ≠ 1 → ∃ τ : P5, τ * σ * τ⁻¹ = c3 := by
  decide +kernel

theorem sym3 : ∀ σ : P5, IsT σ → IsT (σ * c3) → IsT (σ * (c3 * c3)) → σ 3 = 3 ∧ σ 4 = 4 := by
  decide +kernel

theorem exponent : ∀ σ : P5, σ ^ 4 = 1 ∨ σ ^ 5 = 1 ∨ σ ^ 6 = 1 := by
  decide +kernel

theorem q4_pow : ∀ k, k < 4 → (q4 ^ k) 4 = 4 → q4 ^ k = 1 := by
  decide +kernel

theorem exists_kappa : ∀ σ : P5, σ 3 = 3 → σ 4 = 4 → σ * σ = 1 → σ ≠ 1 →
    ∃ κ : P5, κ 3 = 3 ∧ (κ * σ * κ⁻¹) 4 ≠ 4 := by
  decide +kernel

theorem sym3_order : ∀ σ : P5, σ 3 = 3 → σ 4 = 4 → σ ≠ 1 → σ * σ = 1 ∨ σ ^ 3 = 1 := by
  decide +kernel

theorem facts : v1 * v1 = 1 ∧ v2 * v2 = 1 ∧ v1 * v2 = v2 * v1 ∧ v1 ≠ 1 ∧ v2 ≠ 1 ∧
    v1 * v2 ≠ 1 ∧ v2 ≠ v1 ∧ swap 1 2 * v1 * (swap 1 2)⁻¹ = v2 ∧
    swap 1 3 * v1 * (swap 1 3)⁻¹ = v1 * v2 ∧ IsD v1 ∧ q4 3 = 3 ∧ q4 ^ 4 = 1 ∧
    IsD (q4 ^ 2) ∧ q4 ^ 2 ≠ 1 ∧ c3 ^ 3 = 1 ∧ c3 ≠ 1 := by
  decide +kernel

theorem card_fix3 : Fintype.card {σ : P5 // σ 3 = 3} = 24 := by
  decide +kernel

end Paper60.Perm5

#print axioms Paper60.Perm5.classify
#print axioms Paper60.Perm5.sym3
#print axioms Paper60.Perm5.facts
#print axioms Paper60.Perm5.card_fix3
