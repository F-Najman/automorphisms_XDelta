import Paper60.NearHurwitzWork.L192Genus
import Paper60.X0Batch.Starter
import L82SepRealize
import L82Sep192

/-! # Level 192, Δ = ⟨−1, 91, 191⟩: `PowerSeparates` from the Hecke tests at 5 (Worker 2)

**Conditional.** X = X_Δ(192) (`NearHurwitzWork.L192.D192` = Table 1 index 41), d = 7. Frobenius
at `p = 5 ∈ Δ` separates `⟨7⟩` on `V₂(J_Δ(192))` *provided* the two Hecke identities on the complex
cusp forms hold: `T₅² = 4` on `⟨7⟩ = 1` (= S₂(Γ₀(192))) and `T₅(T₅² − 12) = 0` on `⟨7⟩ = −1`
(= S₂(192, (24/·))). These were computed with Magma (`magma_h192.m`) but are NOT formalized: the
checkout has no basis of S₂(Γ_Δ(192)). The separation step is `Sep192.commute_of_commute_frobenius_pow`.
Also `genus_X0_192 : Analytic.genus (gammaDelta 192 ⊤) = 21` (unconditional). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial IndependentWork.HeckeInclusion Paper60.NearHurwitzWork.L192

/-- The diamond ⟨7⟩ at level 192 (it represents the nontrivial coset of Δ). -/
def d7_192 : (ZMod 192)ˣ := ZMod.unitOfCoprime 7 (by decide)

theorem d7_192_not_mem : d7_192 ∉ D192 := fun h ↦ by
  have := mem_D192_iff.mp h
  revert this
  decide +kernel

/-- **`X₀(192)` has genus 21.** -/
theorem genus_X0_192 : Analytic.genus (gammaDelta 192 ⊤) = 21 := by
  apply Paper60.X0Batch.genus_of_checks 192 21 384 0 0 24 gamma0_index
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

/-- The two Hecke tests at 5 on S₂(Γ_Δ(192)) (computed, not formalized). -/
def CuspTests192 : Prop :=
  (∀ f, diamondH (gamma1_le_gammaDelta 192 D192) (gammaDelta_le_gamma0 192 D192) d7_192 f = f →
      aeval (heckeH (gamma1_le_gammaDelta 192 D192) (gammaDelta_le_gamma0 192 D192) 5)
        (X ^ 2 - 4 : Polynomial ℤ) f = 0) ∧
    (∀ f, diamondH (gamma1_le_gammaDelta 192 D192) (gammaDelta_le_gamma0 192 D192) d7_192 f = -f →
      aeval (heckeH (gamma1_le_gammaDelta 192 D192) (gammaDelta_le_gamma0 192 D192) 5)
        (X * (X ^ 2 - 12) : Polynomial ℤ) f = 0)

/-- **Level 192 (conditional on `CuspTests192`).** -/
theorem powerSeparates_192_of_cusp_tests (ht : CuspTests192) :
    PowerSeparates 192 D192 d7_192 := by
  refine powerSeparates_of_realization (p := 5) d7_192 (by decide) (by decide) (by decide) false
    (mem_D192_iff.mpr (by decide +kernel)) (X ^ 2 - 4) (X * (X ^ 2 - 12))
    (Paper60.OggPort.DiamondCompare.diamond_square 192 D192 d7_192
      (mem_D192_iff.mpr (by decide +kernel))) ht.1 ht.2 ?_
  intro G H ε u k hGH hGε hHε hq hε hP hQ hk hu
  simp only [Bool.false_eq_true, ite_false, mul_one, Nat.cast_ofNat] at hq
  refine Sep192.commute_of_commute_frobenius_pow G H ε u hGH hGε hHε hq hε (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) hk hu
  · simpa only [map_sub, map_pow, map_ofNat, aeval_X] using hP x hx
  · simpa only [map_mul, map_sub, map_pow, map_ofNat, aeval_X] using hQ x hx

end Paper60.Lemma82

#print axioms Paper60.Lemma82.d7_192_not_mem
#print axioms Paper60.Lemma82.genus_X0_192
#print axioms Paper60.Lemma82.powerSeparates_192_of_cusp_tests
