import Paper60.X13ModelWork.ModularAutomorphisms.Result
import Paper60.IndependentWork.GenusEnumeration.Result
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus

/-! The level-13 case of the compact analytic classification in Theorem 1.1. -/

namespace Paper60.X13ModelWork.Classification

open CongruenceSubgroup Paper60.Analytic TauCeti ModularAutomorphisms
open IndependentWork.GenusEnumeration (genusTwoCount genusTwoCount_eq_countTable)
open scoped ContDiff Manifold MatrixGroups

theorem genus_pm13 : Analytic.genus (gammaDelta 13 pm13) = 2 := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ cw : FiniteCWType G.CompactifiedQuotient,
        letI := cw
        RiemannSurface.genus G.CompactifiedQuotient = 2
  have h : P (projectiveGroup (Gamma1 13)) :=
    fun _ _ ↦ genus_compactifiedQuotient_Gamma1_thirteen
  rw [projectiveGroup_Gamma1_13] at h
  exact h inferInstance (gammaDelta 13 pm13).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem isModular_pm13 : ∀ u : Aut (gammaDelta 13 pm13), IsModular u := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ u : G.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ G.CompactifiedQuotient,
        ∃ g : Subgroup.normalizer (G : Set PSL(2, ℝ)),
          Subgroup.CompactifiedQuotient.conjBiholomorph
            (Subgroup.conjAct_pointwise_smul_eq_self g.property) = u
  have h : P (projectiveGroup (Gamma1 13)) := fun _ ↦ isModular_of_Gamma1_13
  rw [projectiveGroup_Gamma1_13] at h
  exact h inferInstance

/-- At level 13 the only signed subgroup giving genus at least two is `{±1}`. -/
theorem subgroup_eq_pm13 (Δ : Subgroup (ZMod 13)ˣ) (hneg : (-1 : (ZMod 13)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 13 Δ)) : Δ = pm13 := by
  have hcount : genusTwoCount 13 = 1 := by
    rw [genusTwoCount_eq_countTable (by decide : 13 ≤ 13) (by decide : 13 ≤ 200)]
    decide +kernel
  let S := {D : Subgroup (ZMod 13)ˣ // (-1 : (ZMod 13)ˣ) ∈ D ∧
    ∃ _ : (gammaDelta 13 D).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta 13 D)}
  have hS : Nat.card S = 1 := hcount
  have hsub : Subsingleton S := (Finite.card_le_one_iff_subsingleton).mp (by rw [hS])
  let x : S := ⟨Δ, hneg, inferInstance, hg⟩
  let y : S := ⟨pm13, neg_one_mem_pm13, inferInstance, genus_pm13.ge⟩
  exact congrArg Subtype.val (hsub.elim x y)

/-- Every eligible intermediate curve at level 13 has genus two and twelve automorphisms,
all modular. -/
theorem invariants_for_level (Δ : Subgroup (ZMod 13)ˣ) (hneg : (-1 : (ZMod 13)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 13 Δ)) :
    Analytic.genus (gammaDelta 13 Δ) = 2 ∧ Nat.card (Aut (gammaDelta 13 Δ)) = 12 ∧
      ∀ u : Aut (gammaDelta 13 Δ), IsModular u := by
  rw [subgroup_eq_pm13 Δ hneg hg]
  refine ⟨genus_pm13, ?_, isModular_pm13⟩
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv isModular_pm13),
    ← card_modularAut_congr projectiveGroup_Gamma1_13]
  exact card_modularAut_Gamma1_13

/-- The compact analytic equivalence of Theorem 1.1 at level 13. -/
theorem result_for_level (Δ : Subgroup (ZMod 13)ˣ) (hneg : (-1 : (ZMod 13)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 13 Δ)) :
    (∃ u : Aut (gammaDelta 13 Δ), ¬ IsModular u) ↔ IsExceptionalLevel 13 Δ := by
  constructor
  · rintro ⟨u, hu⟩
    exact (hu ((invariants_for_level Δ hneg hg).2.2 u)).elim
  · intro h
    simp [isExceptionalLevel_iff] at h

end Paper60.X13ModelWork.Classification
