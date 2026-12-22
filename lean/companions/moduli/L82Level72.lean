import L82BridgeIdx4Sep
import L82Bridge
import MFLemma82
import Paper60.Row72Hecke.Assembly
import Paper60.AutomorphismLiftingWork.L72Genus
import CheckSpecializationInjective

/-! # Lemma 8.2(a) at level 72, Δ = ⟨−1, 47⟩, applied to the INTERMEDIATE cover (Worker 1)

Table 1, zero-based row 34 (NOT 35): `Δ = Da = ⟨−1, 47⟩`, genus 25.
**Deviation from the manuscript.** The paper applies Lemma 8.2(a) with
`Δ' = (ℤ/72)ˣ` (deck group `ℤ/2 × ℤ/2`). Here Lemma 8.2(a) is applied to
`Δ = Da ⊂ Db = ⟨−1, 47, 37⟩` (row 35, genus 9), an index-two intermediate cover, with deck
involution `⟨37⟩`. The separation of `⟨37⟩` is the existing Frobenius argument at 37
(`Row72Hecke.Normality.commute_delta_of_commute_frobenius_pow`, Hecke data
`Row72Hecke.T37X_plus`, `Row72Hecke.T37X_minus`).

For the paper's `Δ'`, a separation of a second generator of `(ℤ/72)ˣ / Da` (e.g. `⟨5⟩`)
on `S₂(Γ_Da(72))` is missing. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.Level72

open ModularCurve Paper60.OggPort Paper60.Row72Hecke Polynomial
open Paper60.Arithmetic Paper60.Forget AlgebraicCurve Paper60.Specialization

local notation "Qbar" => AlgebraicClosure ℚ

/-- `⟨37⟩` is power-separated by a Frobenius at 37 on `V₂(J_Da(72))`. -/
theorem powerSeparates_d37 : PowerSeparates 72 Da d37 := by
  have hplus : ∀ f : SX, delta f = f →
      Polynomial.aeval T37X ((X - 6) * (X + 10) * (X - 2) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_sub, map_ofNat, aeval_X]
    exact T37X_plus
  have hminus : ∀ f : SX, delta f = -f →
      Polynomial.aeval T37X (X * (X ^ 2 + 64) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X]
    exact T37X_minus
  refine powerSeparates_of_twisted_involution d37 (p := 37) (by decide) (by decide) (by decide)
    rfl ((X - 6) * (X + 10) * (X - 2)) (X * (X ^ 2 + 64)) delta_sq hplus hminus ?_
  intro G H δ w hGH hGδ hHδ hq hδ hP hQ k hk hw
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, aeval_X] at hP hQ
  rw [Nat.cast_ofNat] at hq
  exact Normality.commute_delta_of_commute_frobenius_pow G H δ w hGH hGδ hHδ hq hδ hP hQ hk hw

theorem Da_lt_Db : Da < Db :=
  lt_of_le_of_ne Da_le_Db fun h => d37_not_mem_Da (h ▸ d37_mem_Db)

theorem relIndex_Da_Db : Da.relIndex Db = 2 := by
  have h := Subgroup.relIndex_mul_index Da_le_Db
  rw [L72a.Da_index, Paper60.L72.D72_index] at h
  omega

/-- The genus of the intermediate Fourier field (row 35) is 9. -/
theorem two_le_genusFF_Db : 2 ≤ genusFF Qbar (xHFunctionFieldBar 72 Db) := by
  rw [Paper60.Specialization.genusFF_eq_analyticGenus 72 Db]
  exact (show Analytic.genus (gammaDelta 72 Db) = 9 from Paper60.L72.genus_H) ▸ (by decide)

/-- Hypothesis of Lemma 8.2(a) for `Da ⊂ Db` (NOT the paper's `Δ' = (ℤ/72)ˣ`). -/
theorem crossVanishes_intermediate {κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qbar}
    (R : RationalCurve 72 Da κ) : CrossVanishes R Db :=
  crossVanishes_of_powerSeparates R Da_le_Db L72a.neg_one_mem_Da relIndex_Da_Db
    d37_mem_Db d37_not_mem_Da powerSeparates_d37

/-- **Lemma 8.2(a) at level 72, intermediate cover.** Lemma 8.2 applied to
`Da = ⟨−1,47⟩ ⊂ Db = ⟨−1,47,37⟩` (index two, deck involution `⟨37⟩`), not to the
paper's `Δ' = (ℤ/72)ˣ`: the deck group is normal, every automorphism of `X_Da(72)`
lies over a unique automorphism of `X_Db(72)`, and if all automorphisms of `X_Db(72)` are
modular then so are all automorphisms of `X_Da(72)`. Unconditional. -/
theorem lemma82_72_intermediate {κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qbar}
    (R : RationalCurve 72 Da κ) (S : RationalCurve 72 Db κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    DescentConclusion Da_le_Db R S ι :=
  lemma82 Da_lt_Db R S L72a.neg_one_mem_Da ι two_le_genusFF_Db
    (Or.inl (crossVanishes_intermediate R))

end Paper60.Lemma82.Level72

#print axioms Paper60.Lemma82.Level72.powerSeparates_d37
#print axioms Paper60.Lemma82.Level72.relIndex_Da_Db
#print axioms Paper60.Lemma82.Level72.two_le_genusFF_Db
#print axioms Paper60.Lemma82.Level72.crossVanishes_intermediate
#print axioms Paper60.Lemma82.Level72.lemma82_72_intermediate
