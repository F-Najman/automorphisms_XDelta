import Paper60.X13ModelWork.ModularAutomorphisms.Result
import Paper60.IndependentWork.GenusEnumeration.Result

/-! Genus and modular automorphism counts on the actual compact analytic curves at level 18. -/

namespace Paper60.X18ModelWork.ModularCount

open CongruenceSubgroup Paper60.Analytic TauCeti
open IndependentWork.GenusEnumeration (genusTwoCount genusTwoCount_eq_countTable)
open X13ModelWork.ModularAutomorphisms (card_modularAut_congr)
open scoped BigOperators MatrixGroups

abbrev pm18 : Subgroup (ZMod 18)ˣ := NormalizerLean.pmOne 18

private theorem neg_one_mem_pm18 : (-1 : (ZMod 18)ˣ) ∈ pm18 := Subgroup.mem_zpowers _

theorem genus_gamma1 : Analytic.genus (Gamma1 18) = 2 := by
  have hi : (Gamma0 18).index = 36 := by
    rw [show (18 : ℕ) = 2 * 9 by decide, Gamma0_index_mul_of_coprime (by decide : Nat.Coprime 2 9),
      Gamma0_prime_index 2 Nat.prime_two, IndependentWork.SmallGenus.gamma0_index_9]
  have hc : (∑ d ∈ (18 : ℕ).divisors, Nat.totient d * Nat.totient (18 / d)) = 32 := by
    decide +kernel
  have h := IndependentWork.SmallGenus.genus_Gamma1_eq 18 (by decide)
  rw [hc, hi, show Nat.totient 18 = 6 by decide +kernel] at h
  omega

theorem projectiveGroup_pm18 :
    projectiveGroup (Gamma1 18) = projectiveGroup (gammaDelta 18 pm18) := by
  have h : gammaDelta 18 pm18 = Gamma1 18 ⊔ Subgroup.zpowers (-1) := by
    rw [gammaDelta_eq_normalizerLean]
    exact NormalizerLean.GammaDelta_pmOne' 18
  rw [h, projectiveGroup, projectiveGroup, Subgroup.map_sup, MonoidHom.map_zpowers]
  have hneg : sl2zToPSL2R (-1 : SL(2, ℤ)) = 1 := by rw [sl2zToPSL2R_neg, map_one]
  rw [hneg, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

theorem genus_pm18 : Analytic.genus (gammaDelta 18 pm18) = 2 := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ cw : FiniteCWType G.CompactifiedQuotient,
        letI := cw
        RiemannSurface.genus G.CompactifiedQuotient = 2
  have h : P (projectiveGroup (Gamma1 18)) := fun _ _ ↦ genus_gamma1
  rw [projectiveGroup_pm18] at h
  exact h inferInstance (gammaDelta 18 pm18).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem card_modularAut_pm18 : Nat.card {u : Aut (gammaDelta 18 pm18) // IsModular u} = 12 := by
  rw [card_modularAut, card_modularQuotient_eq_card_slNormalizerQuotient 18 pm18 neg_one_mem_pm18]
  change Nat.card (NormalizerLean.BG (gammaDeltaReal 18 pm18)) = 12
  rw [gammaDeltaReal_eq_normalizerLean]
  change Nat.card (NormalizerLean.BG (NormalizerLean.pmGamma1R 18)) = 12
  rw [NormalizerLean.card_BG_pmGamma1R' (by decide) (by decide),
    show (18 : ℕ).primeFactors = {2, 3} by decide +kernel,
    show Nat.totient 18 = 6 by decide +kernel]
  decide

theorem card_modularAut_gamma1 : Nat.card {u : Aut (Gamma1 18) // IsModular u} = 12 :=
  (card_modularAut_congr projectiveGroup_pm18).trans card_modularAut_pm18

/-- Every signed intermediate modular curve at level 18 of genus at least two comes from
`{±1}`. -/
theorem subgroup_eq_pm18 (Δ : Subgroup (ZMod 18)ˣ) (hneg : (-1 : (ZMod 18)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 18 Δ)) : Δ = pm18 := by
  have hcount : genusTwoCount 18 = 1 := by
    rw [genusTwoCount_eq_countTable (by decide : 13 ≤ 18) (by decide : 18 ≤ 200)]
    decide +kernel
  let S := {D : Subgroup (ZMod 18)ˣ // (-1 : (ZMod 18)ˣ) ∈ D ∧
    ∃ _ : (gammaDelta 18 D).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta 18 D)}
  have hS : Nat.card S = 1 := hcount
  have hsub : Subsingleton S := (Finite.card_le_one_iff_subsingleton).mp (by rw [hS])
  let x : S := ⟨Δ, hneg, inferInstance, hg⟩
  let y : S := ⟨pm18, neg_one_mem_pm18, inferInstance, genus_pm18.ge⟩
  exact congrArg Subtype.val (hsub.elim x y)

theorem genus_and_card_modularAut_for_level (Δ : Subgroup (ZMod 18)ˣ)
    (hneg : (-1 : (ZMod 18)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta 18 Δ)) :
    Analytic.genus (gammaDelta 18 Δ) = 2 ∧
      Nat.card {u : Aut (gammaDelta 18 Δ) // IsModular u} = 12 := by
  rw [subgroup_eq_pm18 Δ hneg hg]
  exact ⟨genus_pm18, card_modularAut_pm18⟩

end Paper60.X18ModelWork.ModularCount
