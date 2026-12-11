import Paper60.OpenAILevel16Work.Automorphisms
import Paper60.IndependentWork.GenusEnumeration.Result
import Paper60.MainStatement
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus

/-! The `(16, {±1})` case of the compact analytic classification in Theorem 1.1. -/

namespace Paper60.OpenAILevel16Work.Classification

open CongruenceSubgroup Paper60.Analytic TauCeti
open scoped BigOperators ContDiff Manifold MatrixGroups

theorem genus_gamma1 : Analytic.genus (Gamma1 16) = 2 := by
  have hc : Nat.card (projectiveGroup (Gamma1 16)).CuspOrbit = 14 := by
    have h := card_cuspOrbit_Gamma1 16 (by decide) (by decide)
    have hs : (∑ d ∈ (16 : ℕ).divisors, Nat.totient d * Nat.totient (16 / d)) = 28 := by
      decide +kernel
    change 2 * Nat.card (projectiveGroup (Gamma1 16)).CuspOrbit = _ at h
    omega
  have hi : (Gamma1 16).index = 192 := by
    rw [Gamma1_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      show 16 = 2 ^ 4 by decide, Gamma0_prime_power_index 2 Nat.prime_two 4 (by decide)]
    decide +kernel
  have h := twenty_four_mul_genus_compactifiedQuotient_Gamma1_add 16 (by decide)
  change 24 * Analytic.genus (Gamma1 16) +
    12 * Nat.card (projectiveGroup (Gamma1 16)).CuspOrbit = 24 + (Gamma1 16).index at h
  rw [hc, hi] at h
  omega

theorem genus_pmOne : Analytic.genus (gammaDelta 16 (NormalizerLean.pmOne 16)) = 2 := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ h : FiniteCWType G.CompactifiedQuotient,
        letI := h
        RiemannSurface.genus G.CompactifiedQuotient = 2
  have h : P (projectiveGroup (Gamma1 16)) := fun _ _ ↦ genus_gamma1
  rw [ModularCount.projectiveGroup_pmOne] at h
  have hc := (gammaDelta 16 (NormalizerLean.pmOne 16)).isCofinite_map_sl2zToPSL2R
  exact h inferInstance hc.finiteCWType_compactifiedQuotient

theorem isModular_pmOne :
    ∀ u : Aut (gammaDelta 16 (NormalizerLean.pmOne 16)), IsModular u := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ h : DiscreteTopology G,
      letI := h
      ∀ u : G.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ G.CompactifiedQuotient,
        ∃ g : Subgroup.normalizer (G : Set PSL(2, ℝ)),
          Subgroup.CompactifiedQuotient.conjBiholomorph
            (Subgroup.conjAct_pointwise_smul_eq_self g.property) = u
  have h : P (projectiveGroup (Gamma1 16)) := fun _ ↦ Automorphisms.isModular
  rw [ModularCount.projectiveGroup_pmOne] at h
  exact h inferInstance

/-- The analytic classification equivalence for the displayed intermediate curve at level 16. -/
theorem result :
    (∃ u : Aut (gammaDelta 16 (NormalizerLean.pmOne 16)), ¬ IsModular u) ↔
      IsExceptionalLevel 16 (NormalizerLean.pmOne 16) := by
  constructor
  · rintro ⟨u, hu⟩
    exact (hu (isModular_pmOne u)).elim
  · intro h
    simp [isExceptionalLevel_iff] at h

/-- Among the intermediate curves at level 16 only the subgroup `{±1}` gives genus at least two. -/
theorem subgroup_eq_pmOne (Δ : Subgroup (ZMod 16)ˣ) (hneg : (-1 : (ZMod 16)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 16 Δ)) : Δ = NormalizerLean.pmOne 16 := by
  open IndependentWork.GenusEnumeration in
  have hcount : genusTwoCount 16 = 1 := by
    rw [genusTwoCount_eq_countTable (by decide : 13 ≤ 16) (by decide : 16 ≤ 200)]
    decide +kernel
  let S := {D : Subgroup (ZMod 16)ˣ // (-1 : (ZMod 16)ˣ) ∈ D ∧
    ∃ _ : (gammaDelta 16 D).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta 16 D)}
  have hS : Nat.card S = 1 := hcount
  have hsub : Subsingleton S := (Finite.card_le_one_iff_subsingleton).mp (by rw [hS])
  let x : S := ⟨Δ, hneg, inferInstance, hg⟩
  let y : S := ⟨NormalizerLean.pmOne 16, Subgroup.mem_zpowers _, inferInstance,
    genus_pmOne.ge⟩
  exact congrArg Subtype.val (hsub.elim x y)

/-- The genus-at-least-two intermediate curves at level 16 have genus exactly two. -/
theorem genus_for_level (Δ : Subgroup (ZMod 16)ˣ) (hneg : (-1 : (ZMod 16)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 16 Δ)) : Analytic.genus (gammaDelta 16 Δ) = 2 := by
  rw [subgroup_eq_pmOne Δ hneg hg, genus_pmOne]

/-- The compact analytic equivalence of Theorem 1.1 at level 16 for every allowed subgroup. -/
theorem result_for_level (Δ : Subgroup (ZMod 16)ˣ) (hneg : (-1 : (ZMod 16)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 16 Δ)) :
    (∃ u : Aut (gammaDelta 16 Δ), ¬ IsModular u) ↔ IsExceptionalLevel 16 Δ := by
  rw [subgroup_eq_pmOne Δ hneg hg]
  exact result

/-- Every allowed intermediate curve of genus at least two at level 16 has eight automorphisms. -/
theorem card_aut_for_level (Δ : Subgroup (ZMod 16)ˣ) (hneg : (-1 : (ZMod 16)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 16 Δ)) : Nat.card (Aut (gammaDelta 16 Δ)) = 8 := by
  rw [subgroup_eq_pmOne Δ hneg hg]
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      Nat.card (G.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ G.CompactifiedQuotient) = 8
  have h : P (projectiveGroup (Gamma1 16)) := fun _ ↦ Automorphisms.card_aut
  rw [ModularCount.projectiveGroup_pmOne] at h
  exact h inferInstance

/-- All eight automorphisms of a genus-at-least-two intermediate curve at level 16 are modular. -/
theorem card_modular_aut_for_level (Δ : Subgroup (ZMod 16)ˣ)
    (hneg : (-1 : (ZMod 16)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta 16 Δ)) :
    Nat.card {u : Aut (gammaDelta 16 Δ) // IsModular u} = 8 := by
  have hall : ∀ u : Aut (gammaDelta 16 Δ), IsModular u := by
    rw [subgroup_eq_pmOne Δ hneg hg]
    exact isModular_pmOne
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).trans (card_aut_for_level Δ hneg hg)

end Paper60.OpenAILevel16Work.Classification
