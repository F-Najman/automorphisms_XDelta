import CheckSectionThreeCMRank
import CheckLevel63HeckeComparison
import HeckeCusps
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure

/-! Proposition 4.1(c) on the compact analytic curve in the positive marked convention. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "ΓΔ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "PicAction" => analyticBiholomorphPicZero
local notation "δ[" hg "]" => analyticDiamond N Δ (goodPrimeDiamondRepresentative N ℓ hg)

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The marked Hecke divisor keeps the source-fibre ramification multiplicities and
applies the positive diamond at the output. -/
def markedAnalyticHeckePointDivisor (hg : ¬ ℓ ∣ N) (P : XΔ) : WeilDivisor XΔ :=
  WeilDivisor.pushforward δ[hg] (pointDivisor N ℓ Δ hg P)

/-- The marked Hecke action on all divisors of the compact analytic curve. -/
def markedAnalyticHeckeDivisorOperator (hg : ¬ ℓ ∣ N) : WeilDivisor XΔ →+ WeilDivisor XΔ :=
  (WeilDivisor.pushforward δ[hg]).comp (divisorOperator N ℓ Δ hg)

theorem markedAnalyticHeckeDivisorOperator_ofPoint (hg : ¬ ℓ ∣ N) (P : XΔ) :
    markedAnalyticHeckeDivisorOperator N Δ ℓ hg (WeilDivisor.ofPoint P) =
      markedAnalyticHeckePointDivisor N Δ ℓ hg P := by
  rw [markedAnalyticHeckeDivisorOperator, AddMonoidHom.comp_apply, divisorOperator_ofPoint]
  rfl

theorem markedAnalyticHeckePointDivisor_degree (hg : ¬ ℓ ∣ N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (P : XΔ) :
    WeilDivisor.degree (markedAnalyticHeckePointDivisor N Δ ℓ hg P) = (ℓ + 1 : ℕ) := by
  rw [markedAnalyticHeckePointDivisor, WeilDivisor.degree_pushforward, pointDivisor_degree N ℓ Δ hg hs]

private theorem conjugate_trans_mark (hg : ¬ ℓ ∣ N) (v : Analytic.Aut ΓΔ) :
    (((δ[hg]).trans v).trans (δ[hg]).symm).trans δ[hg] = (δ[hg]).trans v := by
  apply Diffeomorph.ext
  intro x
  exact (δ[hg]).apply_symm_apply (v (δ[hg] x))

set_option maxHeartbeats 850000 in
/-- Removing the positive output diamond from the Hecke action conjugates
the target automorphism by the inverse diamond. -/
theorem analyticHeckePointDivisor_twisted_of_markedPicard
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (u v : Analytic.Aut ΓΔ)
    (hPic : let T := markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)
      T.comp (PicAction u) = (PicAction v).comp T)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ)) (P : XΔ) :
    pointDivisor N ℓ Δ hg (u P) =
      WeilDivisor.pushforward (((δ[hg]).trans v).trans (δ[hg]).symm) (pointDivisor N ℓ Δ hg P) := by
  let δ := δ[hg]
  let w := (δ.trans v).trans δ.symm
  have hw : w.trans δ = δ.trans v := conjugate_trans_mark N Δ ℓ hg v
  have hcomp := congrArg (fun f : Analytic.Aut ΓΔ => PicAction f) hw
  rw [analyticAutPicard_comp N Δ w δ, analyticAutPicard_comp N Δ δ v] at hcomp
  have hinj : Function.Injective (PicAction δ) := by
    intro x y heq
    let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) P
    have h := congrArg e heq
    rw [analyticAutComplex_picard N Δ, analyticAutComplex_picard N Δ] at h
    exact e.injective (MulAction.injective _ h)
  have h' : (picardAction N ℓ Δ hg).comp (PicAction u) =
      (PicAction w).comp (picardAction N ℓ Δ hg) := by
    apply AddMonoidHom.ext
    intro x
    apply hinj
    exact (DFunLike.congr_fun hPic x).trans
      (DFunLike.congr_fun hcomp ((picardAction N ℓ Δ hg) x)).symm
  exact correspondence_identity N ℓ Δ hg hs u w h' hgon P

set_option maxHeartbeats 850000 in
/-- The compact analytic gonality argument applies when the Hecke span has
the positive diamond at its output. -/
theorem markedAnalyticHeckePointDivisor_twisted_of_picard
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (u v : Analytic.Aut ΓΔ)
    (hPic : let T := markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)
      T.comp (PicAction u) = (PicAction v).comp T)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ)) (P : XΔ) :
    markedAnalyticHeckePointDivisor N Δ ℓ hg (u P) =
      WeilDivisor.pushforward v (markedAnalyticHeckePointDivisor N Δ ℓ hg P) := by
  have hD := analyticHeckePointDivisor_twisted_of_markedPicard N Δ ℓ hg hs u v hPic hgon P
  unfold markedAnalyticHeckePointDivisor
  rw [hD]
  rw [← AddMonoidHom.comp_apply, ← WeilDivisor.pushforward_comp,
    ← AddMonoidHom.comp_apply (WeilDivisor.pushforward v), ← WeilDivisor.pushforward_comp]
  exact congrArg (fun f : Analytic.Aut ΓΔ =>
    WeilDivisor.pushforward f (pointDivisor N ℓ Δ hg P)) (conjugate_trans_mark N Δ ℓ hg v)

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k]
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

set_option maxHeartbeats 1250000 in
/-- Proposition 4.1(c) for every lift of the prime's cyclotomic action, starting
from an arithmetic automorphism and its realization on the compact curve. -/
theorem markedAnalyticHeckePointDivisor_proposition41c_of_cmProjection_of_descends
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hsurj : Function.Surjective R.cmProjection) {gCM : ℕ}
    (hCMCount : Fintype.card C = 2 * gCM) (hCM : 2 * gCM < Analytic.genus ΓΔ - 1)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ))
    (s : Gal) (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg)
    (a : Fa ≃ₐ[ℚbar] Fa) (u : Analytic.Aut ΓΔ) (hu : AnalyticAutDescends N Δ ι u a) :
    ∃ v : Analytic.Aut ΓΔ, AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ s a) ∧
      ∀ P : XΔ, markedAnalyticHeckePointDivisor N Δ ℓ hg (u P) =
        WeilDivisor.pushforward v (markedAnalyticHeckePointDivisor N Δ ℓ hg P) := by
  obtain ⟨r, hr, hprime⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let : Fact r.Prime := ⟨hprime⟩
  obtain ⟨A, t, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  let x₀ : XΔ := Subgroup.CompactifiedQuotient.ofCusp ((gammaDelta N Δ).cuspOrbitOfSL2Z 1)
  obtain ⟨v, hv, hPic⟩ := markedAnalyticHeckePicard_proposition35_of_cmProjection
    N Δ p k ℓ r hg hs (by omega) κ ι x₀ R hsurj hCMCount hCM A hA t ht a u hu
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA t ht
  have hlifts := (fourierAut_corollary34_of_cmProjection N Δ p k κ ι R hsurj hCMCount hCM a).2.1
  rw [hlifts s t (hsℓ.trans htℓ.symm)]
  exact ⟨v, hv, markedAnalyticHeckePointDivisor_twisted_of_picard N Δ ℓ hg hs u v hPic hgon⟩

set_option maxHeartbeats 1250000 in
/-- Proposition 4.1(c) for every compact analytic automorphism and every lift.
The CM inequality ensures the genus needed for arithmetic descent. -/
theorem markedAnalyticHeckePointDivisor_proposition41c_of_cmProjection
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hsurj : Function.Surjective R.cmProjection) {gCM : ℕ}
    (hCMCount : Fintype.card C = 2 * gCM) (hCM : 2 * gCM < Analytic.genus ΓΔ - 1)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ))
    (s : Gal) (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg) (u : Analytic.Aut ΓΔ) :
    ∃ (a : Fa ≃ₐ[ℚbar] Fa) (v : Analytic.Aut ΓΔ), AnalyticAutDescends N Δ ι u a ∧
      AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ s a) ∧
      ∀ P : XΔ, markedAnalyticHeckePointDivisor N Δ ℓ hg (u P) =
        WeilDivisor.pushforward v (markedAnalyticHeckePointDivisor N Δ ℓ hg P) := by
  obtain ⟨a, ha, _⟩ := existsUnique_arithmeticAutDescends N Δ ι (by omega) u
  obtain ⟨v, hv, h⟩ := markedAnalyticHeckePointDivisor_proposition41c_of_cmProjection_of_descends
    N Δ ℓ p k hg hs κ ι R hsurj hCMCount hCM hgon s hsℓ a u ha
  exact ⟨a, v, ha, hv, h⟩

#print axioms markedAnalyticHeckeDivisorOperator_ofPoint
#print axioms markedAnalyticHeckePointDivisor_degree
#print axioms analyticHeckePointDivisor_twisted_of_markedPicard
#print axioms markedAnalyticHeckePointDivisor_twisted_of_picard
#print axioms markedAnalyticHeckePointDivisor_proposition41c_of_cmProjection_of_descends
#print axioms markedAnalyticHeckePointDivisor_proposition41c_of_cmProjection

end
end Paper60.OggPort
