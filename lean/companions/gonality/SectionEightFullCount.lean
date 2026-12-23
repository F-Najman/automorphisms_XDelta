import SectionEightResidual

/-! # Counting the full good-prime test in Section 8

A lower bound for the number of successful tests gives a lower bound for
modularity and an upper bound for the residual count. The latter uses
disjointness from the five exceptional pairs.
-/

set_option autoImplicit false

namespace Paper60.OggPort.Scan
open Paper60.SectionEight SectionSeven IndependentWork.GenusEnumeration

private theorem count_mono (n : ℕ) [NeZero n]
    {P Q : ∀ (N : ℕ) [NeZero N], Subgroup (ZMod N)ˣ → Prop}
    (h : ∀ H : Subgroup (ZMod n)ˣ, -1 ∈ H → 2 ≤ Analytic.genus (gammaDelta n H) →
      P n H → Q n H) : countWith P n ≤ countWith Q n := by
  unfold countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance,
    h δ.val δ.2.1 δ.2.2.1.choose_spec δ.2.2.2.choose_spec⟩) ?_
  intro _ _ he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

theorem all_le_full (n : ℕ) [NeZero n]
    (h : ∀ H : Subgroup (ZMod n)ˣ, -1 ∈ H → passesFull H) :
    genusTwoCount n ≤ countWith fullTest n := by
  unfold genusTwoCount countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2, inferInstance,
    h δ.val δ.2.1⟩) ?_
  intro _ _ he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

theorem either_le_full (n : ℕ) [NeZero n]
    (h : ∀ H : Subgroup (ZMod n)ˣ, -1 ∈ H →
      2 * Module.finrank ℂ (cmSubspaceDelta n H) + 1 < Analytic.genus (gammaDelta n H)) :
    countWith passesEither n ≤ countWith fullTest n := by
  apply count_mono
  rintro H hs _ ⟨p, hp, hg, ht⟩
  exact ⟨p, hp, hg, Or.inl ⟨h H hs, ht⟩⟩

theorem fullTest_le_modular (n : ℕ) [NeZero n] :
    countWith fullTest n ≤ countWith both n :=
  count_mono n fun H hs hg ht => both_of_full H hs hg ht

theorem residual_of_full {k : ℕ} (h : k ≤ ∑ n ∈ Finset.Icc 13 200, countWith fullTest n) :
    (∑ n ∈ Finset.Icc 13 200, countWith residual n) ≤ 1444 - k := by
  have ht : (∑ n ∈ Finset.Icc 13 200,
      (countWith fullTest n + countWith positive n + countWith residual n)) ≤ 1449 := by
    rw [← pointCount_coverage.1]
    refine Finset.sum_le_sum fun n hn => ?_
    have hl := (Finset.mem_Icc.mp hn).1
    let : NeZero n := ⟨by omega⟩
    exact counts_le n
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at ht
  have := small_positive_count
  omega

#print axioms all_le_full
#print axioms either_le_full
#print axioms fullTest_le_modular
#print axioms residual_of_full

end Paper60.OggPort.Scan
