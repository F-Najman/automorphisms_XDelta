import CheckSectionThreeCM
import CheckArithmeticTateGenusRank

/-! The exact ambient Tate rank derives the non-CM multiplicity in
Corollary 3.4 from the dimension of the CM quotient. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti.RiemannSurface
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k]
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

local notation "genus" => Paper60.Analytic.genus (gammaDelta N Δ)
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)

omit [CharZero k] [DecidableEq I] in
set_option maxHeartbeats 950000 in
/-- If the CM character coordinates have dimension (2g_{CM}) and the
projection is onto, the number of non-CM copies is (g-g_{CM}). -/
theorem card_nonCM_copies_of_cmProjection_surjective
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hsurj : Function.Surjective R.cmProjection) {gCM : ℕ}
    (hCMCount : Fintype.card C = 2 * gCM) :
    Fintype.card I = genus - gCM := by
  let : FiniteDimensional k W := finite_arithmeticJacobianTate N Δ p k IsAlgClosed.lift
  have hrankRange : Module.finrank k (LinearMap.range R.embedding) = 2 * Fintype.card I := by
    rw [← (LinearEquiv.ofInjective R.embedding R.embedding_injective).finrank_eq,
      Module.finrank_pi_fintype]
    simp [R.dimension_two, mul_comm]
  have hrankCM : Module.finrank k (C → k) = 2 * gCM := by
    rw [Module.finrank_pi_fintype]
    simp [hCMCount]
  have h := LinearMap.finrank_range_add_finrank_ker R.cmProjection
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, R.ker_cmProjection, hrankRange, hrankCM,
    finrank_arithmeticJacobianTate_eq_twice_analyticGenus N Δ p k] at h
  omega

set_option maxHeartbeats 950000 in
/-- Fourier-field Corollary 3.4 from the realized CM quotient and its
dimension, with the non-CM multiplicity deduced by rank-nullity. -/
theorem fourierAut_corollary34_of_cmProjection
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hsurj : Function.Surjective R.cmProjection) {gCM : ℕ}
    (hCMCount : Fintype.card C = 2 * gCM) (hCM : 2 * gCM < genus - 1)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s t : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
        cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ t a) ∧
      (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a = arithmeticDiamond N Δ d * a *
          (arithmeticDiamond N Δ d)⁻¹) :=
  fourierAut_corollary34_of_CM N Δ p k κ ι R gCM
    (card_nonCM_copies_of_cmProjection_surjective N Δ p k κ R hsurj hCMCount) hCM a


variable (ℓ r : ℕ) [Fact ℓ.Prime] [Fact r.Prime]

local instance : CompactSpace (Analytic.Curve (gammaDelta N Δ)) :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Proposition 3.5 on the compact analytic model from the realized CM
quotient and its dimension. -/
theorem markedAnalyticHeckePicard_proposition35_of_cmProjection
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ r)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (x₀ : Analytic.Curve (gammaDelta N Δ))
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hsurj : Function.Surjective R.cmProjection) {gCM : ℕ}
    (hCMCount : Fintype.card C = 2 * gCM) (hCM : 2 * gCM < genus - 1)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hsFrob : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (u : Analytic.Aut (gammaDelta N Δ))
    (hu : AnalyticAutDescends N Δ ι u a) :
    ∃ v : Analytic.Aut (gammaDelta N Δ),
      AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ s a) ∧
        let T := markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)
        T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T :=
  markedAnalyticHeckePicard_proposition35_of_CM N Δ p k ℓ r hg hs hne κ ι x₀ R gCM
    (card_nonCM_copies_of_cmProjection_surjective N Δ p k κ R hsurj hCMCount)
    hCM A hA s hsFrob a u hu

#print axioms markedAnalyticHeckePicard_proposition35_of_cmProjection

#print axioms card_nonCM_copies_of_cmProjection_surjective
#print axioms fourierAut_corollary34_of_cmProjection

end
end Paper60.OggPort
