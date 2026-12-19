import Paper60.NormalizerOrder
import NormalizerDelta.Gamma1Count

open CongruenceSubgroup Paper60 Paper60.Analytic NormalizerLean TauCeti
open scoped MatrixGroups Polynomial
noncomputable section
namespace Paper60.OpenAILevel16Work.ModularCount
/-- The projective quotient identifies Γ₁(16) and the intermediate subgroup Γ_{±1}(16). -/
theorem projectiveGroup_pmOne :
    projectiveGroup (Gamma1 16) = projectiveGroup (gammaDelta 16 (NormalizerLean.pmOne 16)) := by
  have hDelta : gammaDelta 16 (NormalizerLean.pmOne 16) = Gamma1 16 ⊔ Subgroup.zpowers (-1) := by
    rw [gammaDelta_eq_normalizerLean]
    exact NormalizerLean.GammaDelta_pmOne' 16
  rw [hDelta, projectiveGroup, projectiveGroup, Subgroup.map_sup, MonoidHom.map_zpowers]
  have hNeg : sl2zToPSL2R (-1 : SL(2, ℤ)) = 1 := by
    rw [sl2zToPSL2R_neg, map_one]
  rw [hNeg, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

theorem result : Nat.card {u : Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 16) // Paper60.Analytic.IsModular u} = 8 := by
  have hMem : (-1 : (ZMod 16)ˣ) ∈ NormalizerLean.pmOne 16 := Subgroup.mem_zpowers _
  have hcard : Nat.card {u : Aut (Gamma1 16) // IsModular u} =
      Nat.card {u : Aut (gammaDelta 16 (NormalizerLean.pmOne 16)) // IsModular u} := by
    rw [card_modularAut, card_modularAut]
    unfold ModularQuotient
    rw [projectiveGroup_pmOne]
  rw [hcard, card_modularAut,
    card_modularQuotient_eq_card_slNormalizerQuotient 16 (NormalizerLean.pmOne 16) hMem]
  change Nat.card (NormalizerLean.BG (gammaDeltaReal 16 (NormalizerLean.pmOne 16))) = 8
  rw [gammaDeltaReal_eq_normalizerLean]
  change Nat.card (NormalizerLean.BG (NormalizerLean.pmGamma1R 16)) = 8
  have hFactors : (16 : ℕ).primeFactors = {2} := by
    have hp : Nat.Prime 2 := by norm_num
    have he : (16 : ℕ) = 2 ^ 4 := by norm_num
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hprime := (Nat.mem_primeFactors.mp h).1
      have hdvd := (Nat.mem_primeFactors.mp h).2.1
      rw [he] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hp, by norm_num, by norm_num⟩
  have hTotient : Nat.totient 16 = 8 := by decide
  rw [NormalizerLean.card_BG_pmGamma1R' (by norm_num) (by norm_num), hFactors, hTotient] <;> norm_num
end Paper60.OpenAILevel16Work.ModularCount
