import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-! # The three cosets of the modular subgroup in the order-48 case -/

namespace Paper60.SectionEight.Central48

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- The action on the three cosets of a self-normalizing subgroup of order 16
in a group of order 48 realizes the full symmetric group. Its kernel is the
normal core, of order eight. -/
theorem coset_action (M : Subgroup G) (hG : Nat.card G = 48) (hM : Nat.card M = 16)
    (hn : normalizer (M : Set G) = M) :
    Nat.card (G ⧸ M) = 3 ∧ Function.Surjective (MulAction.toPermHom G (G ⧸ M)) ∧
      Nat.card M.normalCore = 8 := by
  have hi : M.index = 3 := by
    rw [M.index_eq_card_div, hG, hM]
  have hi' : M.normalCore.index = 6 := by
    have hu := M.index_normalCore_le_factorial_index
    have hl := index_dvd_of_le M.normalCore_le
    rw [hi] at hu hl
    have hn' : M.normalCore.index ≠ 3 := by
      intro h3
      have he := eq_of_index_dvd_index M.normalCore_le (h3.trans hi.symm).dvd
      rw [← he, normalizer_eq_top, eq_comm, ← index_eq_one, h3] at hn
      contradiction
    have hp := M.normalCore.index_pos
    change M.normalCore.index ≤ 6 at hu
    omega
  have hc : Nat.card (G ⧸ M) = 3 := M.index_eq_card.symm.trans hi
  refine ⟨hc, ?_, ?_⟩
  · rw [← MonoidHom.range_eq_top]
    apply eq_of_le_of_card_ge le_top
    rw [card_top, Nat.card_perm, hc, ← index_ker, ← normalCore_eq_ker, hi']
    decide
  · have := M.normalCore.index_mul_card
    rw [hi', hG] at this
    omega

end Paper60.SectionEight.Central48
