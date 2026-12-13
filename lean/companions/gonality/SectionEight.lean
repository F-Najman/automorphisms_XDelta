import SectionSeven
import Paper60.SectionEight.PointCount

/-! # The geometric implications of the small-level count -/

namespace Paper60.SectionEight

open IndependentWork.GenusEnumeration SectionSeven GonalityBridge Levels
open TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

/-- Count actual signed subgroups of genus at least two satisfying a condition on
the associated curve. -/
noncomputable def countWith (P : ∀ (N : ℕ) [NeZero N], Subgroup (ZMod N)ˣ → Prop)
    (N : ℕ) : ℕ :=
  Nat.card {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
    (∃ _ : (gammaDelta N Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta N Δ)) ∧
      ∃ _ : NeZero N, P N Δ}

def strictAtLeastPrime (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  2 * (leastMissingPrime N + 1) <
    gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N Δ)))

def passesEither (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p

theorem pointCount_le_strict (N : ℕ) [NeZero N] :
    signedPassingCount N ≤ countWith strictAtLeastPrime N := by
  unfold signedPassingCount countWith
  refine Nat.card_le_card_of_injective (fun Δ => ⟨Δ.val, Δ.2.1, Δ.2.2.1, inferInstance,
    strict_gammaDelta_of_pointCount Δ.val Δ.2.1 Δ.2.2.2⟩) ?_
  intro _ _ he
  have heq := congrArg Subtype.val he
  exact Subtype.ext heq

theorem strict_le_either (N : ℕ) [NeZero N] :
    countWith strictAtLeastPrime N ≤ countWith passesEither N := by
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  unfold countWith
  refine Nat.card_le_card_of_injective (fun Δ => ⟨Δ.val, Δ.2.1, Δ.2.2.1, inferInstance,
    leastMissingPrime N, hp, hg, Or.inl Δ.2.2.2.choose_spec⟩) ?_
  intro _ _ he
  have heq := congrArg Subtype.val he
  exact Subtype.ext heq

theorem small_levels_gonality :
    978 ≤ ∑ N ∈ Finset.Icc 13 200, countWith strictAtLeastPrime N := by
  rw [← pointCount_coverage.2]
  apply Finset.sum_le_sum
  intro N hN
  let : NeZero N := ⟨by have := (Finset.mem_Icc.mp hN).1; omega⟩
  exact pointCount_le_strict N

/-- Level 105 has sixteen eligible subgroups and the point-count estimate
covers fifteen of them. The trace at 11 also covers the last subgroup. -/
theorem level105_either : 16 ≤ countWith passesEither 105 := by
  have hc : genusTwoCount 105 = 16 :=
    (genusTwoCount_eq_countTable (by decide) (by decide)).trans (by decide +kernel)
  rw [← hc]
  unfold genusTwoCount countWith
  refine Nat.card_le_card_of_injective (fun Δ => ⟨Δ.val, Δ.2.1, Δ.2.2, inferInstance,
    11, by decide, by decide, Or.inr (strictTraceDelta_of_105 (by decide))⟩) ?_
  intro _ _ he
  have heq := congrArg Subtype.val he
  exact Subtype.ext heq

/-- This lower bound concerns only the strict trace or gonality inequality.
The CM condition is a separate input in both branches. -/
theorem small_levels_either :
    979 ≤ ∑ N ∈ Finset.Icc 13 200, countWith passesEither N := by
  have hs : ∑ N ∈ Finset.Icc 13 200,
      (signedPassingCount N + if N = 105 then 1 else 0) = 979 := by
    rw [Finset.sum_add_distrib, pointCount_coverage.2]
    simp
  rw [← hs]
  apply Finset.sum_le_sum
  intro N hN
  by_cases h : N = 105
  · subst N
    have hc : signedPassingCount 105 = 15 :=
      (signedPassingCount_eq_table (by decide) (by decide)).trans (by decide +kernel)
    rw [hc, ite_eq_left rfl]
    exact level105_either
  let : NeZero N := ⟨by have := (Finset.mem_Icc.mp hN).1; omega⟩
  rw [ite_eq_right h, add_zero]
  exact (pointCount_le_strict N).trans (strict_le_either N)

end Paper60.SectionEight
