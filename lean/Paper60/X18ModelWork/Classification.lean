import Paper60.X18ModelWork.Automorphisms
import Paper60.MainStatement

/-! The level-18 case of the compact analytic classification in Theorem 1.1. -/

namespace Paper60.X18ModelWork.Classification

open CongruenceSubgroup Paper60.Analytic ModularCount
open scoped ContDiff Manifold MatrixGroups

private theorem isModular_pm18 : ∀ u : Aut (gammaDelta 18 pm18), IsModular u := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ u : G.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ G.CompactifiedQuotient,
        ∃ g : Subgroup.normalizer (G : Set PSL(2, ℝ)),
          Subgroup.CompactifiedQuotient.conjBiholomorph
            (Subgroup.conjAct_pointwise_smul_eq_self g.property) = u
  have h : P (projectiveGroup (Gamma1 18)) := fun _ ↦ Automorphisms.isModular
  rw [projectiveGroup_pm18] at h
  exact h inferInstance

/-- At level 18, each signed intermediate curve of genus at least two has genus two and
twelve automorphisms, all modular. -/
theorem invariants_for_level (Δ : Subgroup (ZMod 18)ˣ) (hneg : (-1 : (ZMod 18)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 18 Δ)) :
    Analytic.genus (gammaDelta 18 Δ) = 2 ∧ Nat.card (Aut (gammaDelta 18 Δ)) = 12 ∧
      ∀ u : Aut (gammaDelta 18 Δ), IsModular u := by
  rw [subgroup_eq_pm18 Δ hneg hg]
  refine ⟨genus_pm18, ?_, isModular_pm18⟩
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv isModular_pm18)]
  exact card_modularAut_pm18

/-- The compact analytic equivalence of Theorem 1.1 for every eligible level-18 subgroup. -/
theorem result_for_level (Δ : Subgroup (ZMod 18)ˣ) (hneg : (-1 : (ZMod 18)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 18 Δ)) :
    (∃ u : Aut (gammaDelta 18 Δ), ¬ IsModular u) ↔ IsExceptionalLevel 18 Δ := by
  constructor
  · rintro ⟨u, hu⟩
    exact (hu ((invariants_for_level Δ hneg hg).2.2 u)).elim
  · intro h
    simp [isExceptionalLevel_iff] at h

end Paper60.X18ModelWork.Classification
