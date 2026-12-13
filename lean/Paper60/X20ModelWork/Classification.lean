import Paper60.X20ModelWork.AutomorphismBound
import Paper60.MainStatement

/-! The level-20 case of the compact analytic classification in Theorem 1.1. -/

namespace Paper60.X20ModelWork

open CongruenceSubgroup Paper60.Analytic ModularCount
open scoped ContDiff Manifold MatrixGroups

private theorem isModular_pm20 : ∀ u : Aut (gammaDelta 20 pm20), IsModular u := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ u : G.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ G.CompactifiedQuotient,
        ∃ g : Subgroup.normalizer (G : Set PSL(2, ℝ)),
          Subgroup.CompactifiedQuotient.conjBiholomorph
            (Subgroup.conjAct_pointwise_smul_eq_self g.property) = u
  have h : P (projectiveGroup (Gamma1 20)) := fun _ ↦ all_modular
  rw [projectiveGroup_pm20] at h
  exact h inferInstance

/-- At level 20, each signed intermediate curve of genus at least two has genus three and
sixteen automorphisms, all modular. -/
theorem invariants_for_level (Δ : Subgroup (ZMod 20)ˣ) (hneg : (-1 : (ZMod 20)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 20 Δ)) :
    Analytic.genus (gammaDelta 20 Δ) = 3 ∧ Nat.card (Aut (gammaDelta 20 Δ)) = 16 ∧
      ∀ u : Aut (gammaDelta 20 Δ), IsModular u := by
  rw [subgroup_eq_pm20 Δ hneg hg]
  refine ⟨genus_pm20, ?_, isModular_pm20⟩
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv isModular_pm20)]
  exact card_modularAut_pm20

/-- The compact analytic equivalence of Theorem 1.1 for every eligible level-20 subgroup. -/
theorem result_for_level (Δ : Subgroup (ZMod 20)ˣ) (hneg : (-1 : (ZMod 20)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 20 Δ)) :
    (∃ u : Aut (gammaDelta 20 Δ), ¬ IsModular u) ↔ IsExceptionalLevel 20 Δ := by
  constructor
  · rintro ⟨u, hu⟩
    exact (hu ((invariants_for_level Δ hneg hg).2.2 u)).elim
  · intro h
    simp [isExceptionalLevel_iff] at h

end Paper60.X20ModelWork
