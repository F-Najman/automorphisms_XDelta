import Paper60.X13ModelWork.ModularAutomorphisms.Result
import Paper60.IndependentWork.GenusEnumeration.Result

/-! Genus and modular automorphism counts on the actual compact analytic curves at level 20. -/

namespace Paper60.X20ModelWork.ModularCount

open CongruenceSubgroup Paper60.Analytic TauCeti
open IndependentWork.GenusEnumeration (genusTwoCount genusTwoCount_eq_countTable)
open X13ModelWork.ModularAutomorphisms (card_modularAut_congr)
open scoped BigOperators MatrixGroups

abbrev pm20 : Subgroup (ZMod 20)ˣ := NormalizerLean.pmOne 20

private theorem neg_one_mem_pm20 : (-1 : (ZMod 20)ˣ) ∈ pm20 := Subgroup.mem_zpowers _

theorem genus_gamma1 : Analytic.genus (Gamma1 20) = 3 := by
  have hi : (Gamma0 20).index = 36 := by
    rw [show (20 : ℕ) = 4 * 5 by decide, Gamma0_index_mul_of_coprime (by decide : Nat.Coprime 4 5),
      Gamma0_prime_index 5 (by decide), show (4 : ℕ) = 2 ^ 2 by decide,
      Gamma0_prime_power_index 2 Nat.prime_two 2 (by decide)]
    decide
  have hc : (∑ d ∈ (20 : ℕ).divisors, Nat.totient d * Nat.totient (20 / d)) = 40 := by
    decide +kernel
  have h := IndependentWork.SmallGenus.genus_Gamma1_eq 20 (by decide)
  rw [hc, hi, show Nat.totient 20 = 8 by decide +kernel] at h
  omega

theorem projectiveGroup_pm20 :
    projectiveGroup (Gamma1 20) = projectiveGroup (gammaDelta 20 pm20) := by
  have h : gammaDelta 20 pm20 = Gamma1 20 ⊔ Subgroup.zpowers (-1) := by
    rw [gammaDelta_eq_normalizerLean]
    exact NormalizerLean.GammaDelta_pmOne' 20
  rw [h, projectiveGroup, projectiveGroup, Subgroup.map_sup, MonoidHom.map_zpowers]
  have hneg : sl2zToPSL2R (-1 : SL(2, ℤ)) = 1 := by rw [sl2zToPSL2R_neg, map_one]
  rw [hneg, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

theorem genus_pm20 : Analytic.genus (gammaDelta 20 pm20) = 3 := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      letI := d
      ∀ cw : FiniteCWType G.CompactifiedQuotient,
        letI := cw
        RiemannSurface.genus G.CompactifiedQuotient = 3
  have h : P (projectiveGroup (Gamma1 20)) := fun _ _ ↦ genus_gamma1
  rw [projectiveGroup_pm20] at h
  exact h inferInstance (gammaDelta 20 pm20).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem card_modularAut_pm20 : Nat.card {u : Aut (gammaDelta 20 pm20) // IsModular u} = 16 := by
  rw [card_modularAut, card_modularQuotient_eq_card_slNormalizerQuotient 20 pm20 neg_one_mem_pm20]
  change Nat.card (NormalizerLean.BG (gammaDeltaReal 20 pm20)) = 16
  rw [gammaDeltaReal_eq_normalizerLean]
  change Nat.card (NormalizerLean.BG (NormalizerLean.pmGamma1R 20)) = 16
  rw [NormalizerLean.card_BG_pmGamma1R' (by decide) (by decide),
    show (20 : ℕ).primeFactors = {2, 5} by decide +kernel,
    show Nat.totient 20 = 8 by decide +kernel]
  decide

theorem card_modularAut_gamma1 : Nat.card {u : Aut (Gamma1 20) // IsModular u} = 16 :=
  (card_modularAut_congr projectiveGroup_pm20).trans card_modularAut_pm20

/-- Every signed intermediate modular curve at level 20 of genus at least two comes from
`{±1}`. -/
theorem subgroup_eq_pm20 (Δ : Subgroup (ZMod 20)ˣ) (hneg : (-1 : (ZMod 20)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 20 Δ)) : Δ = pm20 := by
  have hcount : genusTwoCount 20 = 1 := by
    rw [genusTwoCount_eq_countTable (by decide : 13 ≤ 20) (by decide : 20 ≤ 200)]
    decide +kernel
  let S := {D : Subgroup (ZMod 20)ˣ // (-1 : (ZMod 20)ˣ) ∈ D ∧
    ∃ _ : (gammaDelta 20 D).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta 20 D)}
  have hS : Nat.card S = 1 := hcount
  have hsub : Subsingleton S := (Finite.card_le_one_iff_subsingleton).mp (by rw [hS])
  let x : S := ⟨Δ, hneg, inferInstance, hg⟩
  let y : S := ⟨pm20, neg_one_mem_pm20, inferInstance, by rw [genus_pm20]; decide⟩
  exact congrArg Subtype.val (hsub.elim x y)

theorem genus_and_card_modularAut_for_level (Δ : Subgroup (ZMod 20)ˣ)
    (hneg : (-1 : (ZMod 20)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta 20 Δ)) :
    Analytic.genus (gammaDelta 20 Δ) = 3 ∧
      Nat.card {u : Aut (gammaDelta 20 Δ) // IsModular u} = 16 := by
  rw [subgroup_eq_pm20 Δ hneg hg]
  exact ⟨genus_pm20, card_modularAut_pm20⟩

end Paper60.X20ModelWork.ModularCount
