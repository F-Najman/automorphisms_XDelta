import L82BridgeIdx4Sep
import L82Bridge
import MFLemma82
import Paper60.Row48Hecke.Assembly
import Paper60.AutomorphismLiftingWork.L48Genus
import CheckSpecializationInjective

/-! # Lemma 8.2(a) at level 48, applied to the INTERMEDIATE cover (Worker 1)

Table 1, zero-based row 23: `Δ = Da = ⟨−1, 25, 47⟩`, genus 13.
**Deviation from the manuscript.** The paper applies Lemma 8.2(a) with
`Δ' = (ℤ/48)ˣ` (deck group `ℤ/2 × ℤ/2`). Here Lemma 8.2(a) is applied to
`Δ = Da ⊂ Db = ⟨−1, 37, 47⟩` (row 24, genus 5), an index-two intermediate cover, with deck
involution `⟨13⟩`. The separation of `⟨13⟩` is the existing Frobenius argument at 13
(`Row48Hecke.Normality.commute_delta_of_commute_frobenius_pow`, Hecke data
`Row48Hecke.T13X_add_two`, `Row48Hecke.T13X_cube`).

For the paper's `Δ'`, a separation of a second generator of `(ℤ/48)ˣ / Da` (e.g. `⟨5⟩`)
on `S₂(Γ_Da(48))` is missing. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.Level48

open ModularCurve Paper60.OggPort Paper60.Row48Hecke Polynomial
open Paper60.Arithmetic Paper60.Forget AlgebraicCurve Paper60.Specialization

local notation "Qbar" => AlgebraicClosure ℚ

/-- `⟨13⟩` is power-separated by a Frobenius at 13 on `V₂(J_Da(48))`. -/
theorem powerSeparates_d13 : PowerSeparates 48 Da d13 := by
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T13X (X + 2 : Polynomial ℤ) f = 0 := by
    simp only [map_add, map_ofNat, aeval_X]
    exact T13X_add_two
  have hminus : ∀ f : SX, delta f = -f →
      Polynomial.aeval T13X (X * (X ^ 2 + 16) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X]
    exact T13X_cube
  refine powerSeparates_of_twisted_involution d13 (p := 13) (by decide) (by decide) (by decide)
    rfl (X + 2) (X * (X ^ 2 + 16)) delta_sq hplus hminus ?_
  intro G H δ w hGH hGδ hHδ hq hδ hP hQ k hk hw
  simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X] at hP hQ
  rw [Nat.cast_ofNat] at hq
  exact Normality.commute_delta_of_commute_frobenius_pow G H δ w hGH hGδ hHδ hq hδ hP hQ hk hw

theorem Da_lt_Db : Da < Db :=
  lt_of_le_of_ne Da_le_Db fun h => d13_not_mem_Da (h ▸ d13_mem_Db)

theorem relIndex_Da_Db : Da.relIndex Db = 2 := by
  have h := Subgroup.relIndex_mul_index Da_le_Db
  rw [L48a.Da_index, Paper60.L48.D48_index] at h
  omega

/-- The genus of the intermediate Fourier field (row 24) is 5. -/
theorem two_le_genusFF_Db : 2 ≤ genusFF Qbar (xHFunctionFieldBar 48 Db) := by
  rw [Paper60.Specialization.genusFF_eq_analyticGenus 48 Db]
  exact (show Analytic.genus (gammaDelta 48 Db) = 5 from Paper60.L48.genus_H) ▸ (by decide)

/-- Hypothesis of Lemma 8.2(a) for `Da ⊂ Db` (NOT the paper's `Δ' = (ℤ/48)ˣ`). -/
theorem crossVanishes_intermediate {κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar}
    (R : RationalCurve 48 Da κ) : CrossVanishes R Db :=
  crossVanishes_of_powerSeparates R Da_le_Db L48a.neg_one_mem_Da relIndex_Da_Db
    d13_mem_Db d13_not_mem_Da powerSeparates_d13

/-- **Lemma 8.2(a) at level 48, intermediate cover.** Lemma 8.2 applied to
`Da = ⟨−1,25,47⟩ ⊂ Db = ⟨−1,37,47⟩` (index two, deck involution `⟨13⟩`), not to the
paper's `Δ' = (ℤ/48)ˣ`: the deck group is normal, every automorphism of `X_Da(48)`
lies over a unique automorphism of `X_Db(48)`, and if all automorphisms of `X_Db(48)` are
modular then so are all automorphisms of `X_Da(48)`. Unconditional. -/
theorem lemma82_48_intermediate {κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar}
    (R : RationalCurve 48 Da κ) (S : RationalCurve 48 Db κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    DescentConclusion Da_le_Db R S ι :=
  lemma82 Da_lt_Db R S L48a.neg_one_mem_Da ι two_le_genusFF_Db
    (Or.inl (crossVanishes_intermediate R))

end Paper60.Lemma82.Level48

#print axioms Paper60.Lemma82.Level48.powerSeparates_d13
#print axioms Paper60.Lemma82.Level48.relIndex_Da_Db
#print axioms Paper60.Lemma82.Level48.two_le_genusFF_Db
#print axioms Paper60.Lemma82.Level48.crossVanishes_intermediate
#print axioms Paper60.Lemma82.Level48.lemma82_48_intermediate
