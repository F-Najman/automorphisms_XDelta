import P56Marked
import P56Eigenforms

/-! # Paper 60, Proposition 4.1 and Theorem 5.6

The rational curve, simultaneous Hecke eigenbasis and CM factor all
exist. A single choice works for all primes, lifts and automorphisms.
The normalizer coset is unique. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open Paper60.OneCorrespondence Paper60.SectionThree
open TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open NeronModelInfra
variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase

open Paper60.Weber Paper60.CMComparison Paper60.SectionSeven AlgebraicGeometry
open IndependentWork.HeckeInclusion
attribute [local instance high] RatFunc.instAlgebraOfPolynomial
variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
local notation "r" => Weighted.realize
local notation "MQ" => Analytic.ModularQuotient ΓΔ

include hs in
/-- The projective real normalizer modulo the projective congruence
subgroup parametrizes the geometric automorphisms without repetitions. -/
theorem normalizer_coset (ι : Qbar →ₐ[ℚ] ℂ) (h : AdmitsPrime Δ) (u : CurveAut R) :
    ∃! q : MQ, ∀ x : Pt,
      r ι R (points R u x) = Analytic.normalizerAut (H := ΓΔ) q.out (r ι R x) := by
  obtain ⟨g,hg⟩ := theorem56_marked R ι hs h u
  let q : MQ := QuotientGroup.mk g
  have he : Analytic.normalizerAut (H := ΓΔ) q.out = Analytic.normalizerAut g :=
    (Analytic.normalizerAut_eq_iff ΓΔ).mpr (Quotient.out_eq q)
  refine ⟨q, fun x => ?_, fun t ht => ?_⟩
  · rw [he]
    exact points_descend R ι hg x
  · have hd := (descends_iff_points R ι h.genus u _).mpr ht
    have e := (Analytic.normalizerAut_eq_iff ΓΔ).mp
      (analyticAut_eq_of_common_descent N Δ ι hd hg)
    exact (Quotient.out_eq t).symm.trans e

include hs in
/-- Simultaneous realization of the two frozen statements, including a
compatible marked model, the geometric CM dimension and a single
eigenbasis for all positive indices prime to the level. -/
theorem paper60_criterion (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) :
    ∃ (S : RationalCurve N Δ κ) (L : CurveModel ℚ (RatFunc ℚ)) (_ : JMap N Δ κ S.model L)
      (ι : Qbar →ₐ[ℚ] ℂ)
      (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ) (C : Factor I.fourier A.op)
      (b : Module.Basis (Fin (Module.finrank ℂ (SH ΓΔ))) ℂ (SH ΓΔ))
      (a : Fin (Module.finrank ℂ (SH ΓΔ)) → ℕ → ℂ),
      Compatible ι κ ∧ I.C = S.fibre.model ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      Basis.AllGood Δ b a ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N),
        (Tests Δ ℓ ↔ EigenTests b a ℓ (Module.finrank ℂ (cmSubspaceDelta N Δ))) ∧
          Proposition41 S ℓ hg) ∧ Theorem56 S := by
  obtain ⟨S,L,J,ι,hi,_⟩ := arithmetic_descent hs κ
  obtain ⟨I,A,C,_,he,hc,_⟩ := simultaneous S
  obtain ⟨b,a,hb⟩ := Basis.exists_allGood Δ
  exact ⟨S,L,J,ι,I,A,C,b,a,hi,he,hc,hb,
    fun _ _ hg => ⟨tests_basis hg hb.good, proposition41_statement S hg hs⟩,
    theorem56_statement S hs⟩

#print axioms proposition41
#print axioms proposition41_statement
#print axioms proposition41_divisors
#print axioms proposition41_kernels
#print axioms proposition41_basis
#print axioms theorem56_marked
#print axioms theorem56
#print axioms theorem56_statement
#print axioms theorem56_basis
#print axioms normalizer_coset
#print axioms finite_fibre
#print axioms theorem56_fibres
#print axioms paper60_criterion

end
end Paper60.Criterion
