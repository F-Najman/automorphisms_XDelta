import Paper60.NearHurwitzWork.L75Genus
import L82SepGeneric

/-! # Level 75, Δ = ⟨−1, 59⟩: `PowerSeparates` from the Hecke tests at 11 (Worker 2)

**CONDITIONAL on `CuspTests75`.** X = X_Δ(75) (`NearHurwitzWork.L75.D75` = Table 1 index 36),
Δ' = ⟨−1, 4, 26⟩ = units ≡ ±1 mod 5 (`OpusFour.Table2Row2.Da`), Δ'/Δ of order 2, d = 11 ∈ Δ' \ Δ.
At `p = 11` (⟨11⟩ = ⟨d⟩, twisted case) Magma (`magma/sepsearch.m`, `magma/out75.txt`) gives
`(T₁₁ − 2)(T₁₁ + 4) = 0` on `⟨11⟩ = 1` (= S₂(Γ₀(75)) ⊕ S₂(75, (·/5))) and `T₁₁ = 0` on `⟨11⟩ = −1`
(the two characters of order 4 trivial on Δ). These identities are NOT formalized (no basis of
S₂(Γ_Δ(75)) in the checkout). Given them, `powerSeparates_of_cusp_tests` applies with
`cs = [2, −4]` (11 ∤ 4, 11 ∤ 16). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial IndependentWork.HeckeInclusion Paper60.NearHurwitzWork.L75

/-- The diamond ⟨11⟩ at level 75; it represents the nontrivial coset of Δ in Δ'. -/
def d11_75 : (ZMod 75)ˣ := ZMod.unitOfCoprime 11 (by decide)

theorem d11_75_not_mem : d11_75 ∉ D75 := fun h ↦ by
  have := mem_D75_iff.mp h
  revert this
  decide +kernel

/-- The two Hecke tests at 11 on S₂(Γ_Δ(75)) (computed with Magma, NOT formalized). -/
def CuspTests75 : Prop :=
  (∀ f, diamondH (gamma1_le_gammaDelta 75 D75) (gammaDelta_le_gamma0 75 D75) d11_75 f = f →
      aeval (heckeH (gamma1_le_gammaDelta 75 D75) (gammaDelta_le_gamma0 75 D75) 11)
        ((X - 2) * (X + 4) : Polynomial ℤ) f = 0) ∧
    (∀ f, diamondH (gamma1_le_gammaDelta 75 D75) (gammaDelta_le_gamma0 75 D75) d11_75 f = -f →
      heckeH (gamma1_le_gammaDelta 75 D75) (gammaDelta_le_gamma0 75 D75) 11 f = 0)

theorem plusPoly_75 : plusPoly [2, -4] [] = ((X - 2) * (X + 4) : Polynomial ℤ) := by
  simp only [plusPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [map_neg, C_ofNat]
  ring

/-- **Level 75 (CONDITIONAL on `CuspTests75`).** -/
theorem powerSeparates_75_of_cusp_tests (ht : CuspTests75) : PowerSeparates 75 D75 d11_75 := by
  refine powerSeparates_of_cusp_tests (p := 11) d11_75 (by decide) (by decide) (by decide) true rfl
    [2, -4] [] (by decide) (by decide)
    (Paper60.OggPort.DiamondCompare.diamond_square 75 D75 d11_75
      (mem_D75_iff.mpr (by decide +kernel))) ?_ ht.2
  intro f hf
  rw [plusPoly_75]
  exact ht.1 f hf

end Paper60.Lemma82

#print axioms Paper60.Lemma82.d11_75_not_mem
#print axioms Paper60.Lemma82.powerSeparates_75_of_cusp_tests
