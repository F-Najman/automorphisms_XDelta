import CheckArithmeticNonCMFaithfulness
import CheckCorollary34Hecke
import CheckFourierGenus

set_option autoImplicit false

/-! The numerical condition (CM) gives a detecting non-CM Tate subspace,
and the resulting descent supplies the diamond identity for Proposition 3.5. -/

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve
  Paper60.GonalityBridge Paper60.Hecke Paper60.OggHecke
open TauCeti.RiemannSurface
open scoped Manifold TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k]
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
variable {C : Type*}

local notation "ΓΔ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve ΓΔ
local notation "g" => Paper60.Analytic.genus ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "D" => arithmeticDiamond N Δ

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Corollary 3.4 on the Fourier field, given the non-CM newform realization
and the dimension (g-g_{CM}) with oldform multiplicities counted. -/
theorem fourierAut_corollary34_of_CM
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (gCM : ℕ) (hsize : Fintype.card I = g - gCM) (hCM : 2 * gCM < g - 1)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s t : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
        cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ t a) ∧
      (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a = D d * a * (D d)⁻¹) := by
  have hrankRange : Module.finrank k (LinearMap.range R.embedding) = 2 * (g - gCM) := by
    rw [← (LinearEquiv.ofInjective R.embedding R.embedding_injective).finrank_eq,
      Module.finrank_pi_fintype]
    simp [R.dimension_two, hsize, mul_comm]
  have hg : 2 ≤ TauCeti.genus ℂ (laurentBaseChange ℂ (xHFunctionField N Δ)) := by
    rw [genus_complexFourierField_eq_analyticGenus N Δ]
    omega
  have hlarge : TauCeti.genus ℂ (laurentBaseChange ℂ (xHFunctionField N Δ)) + 1 <
      Module.finrank k (LinearMap.range R.embedding) := by
    rw [genus_complexFourierField_eq_analyticGenus N Δ, hrankRange]
    omega
  have hdetect := fun b hb => arithmeticAut_eq_one_of_fixed_tate_rank N Δ p k ι
    hg (LinearMap.range R.embedding) hlarge b hb
  obtain ⟨hdesc, hinv, hdiam⟩ :=
    fourierAut_cyclotomic_descends_and_diamond_of_newformRealization N Δ p k κ R hdetect a
  exact ⟨hdesc, fun s t hst => cyclotomicDiamondConj_eq_of_character_eq N Δ κ a hinv s t hst, hdiam⟩

variable (ℓ r : ℕ) [Fact ℓ.Prime] [Fact r.Prime]

/-- Proposition 3.5 for the diamond-corrected compact analytic Hecke operator.
Any prime (p) can be used for the non-CM realization, while (r
eell) is used
for the whole-Jacobian Frobenius argument. -/
theorem markedAnalyticHeckePicard_proposition35_of_CM
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ r)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (gCM : ℕ) (hsize : Fintype.card I = g - gCM) (hCM : 2 * gCM < g - 1)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hsFrob : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (u : Analytic.Aut ΓΔ)
    (hu : AnalyticAutDescends N Δ ι u a) :
    ∃ v : Analytic.Aut ΓΔ, AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ s a) ∧
      let T := markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)
      T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T := by
  have hdiam := (fourierAut_corollary34_of_CM N Δ p k κ ι R gCM hsize hCM a).2.2
  have hd := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hsFrob
  have hd₂ : levelCyclotomicCharacter N κ (s * s) = (primeDiamond hg) ^ 2 := by
    rw [map_mul, hd, pow_two]
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι (cyclotomicDiamondConj N Δ κ s a)
  exact ⟨v, hv, markedAnalyticHeckePicard_twisted_of_cyclotomicConj N Δ r ℓ hg hs hne
    (goodPrimeDiamondRepresentative N ℓ hg) (goodPrimeDiamondRepresentative_label N ℓ hg)
    κ ι x₀ A hA s hsFrob a u v hu hv (hdiam _ _ hd₂)⟩

#print axioms fourierAut_corollary34_of_CM
#print axioms markedAnalyticHeckePicard_proposition35_of_CM

end
end Paper60.OggPort
