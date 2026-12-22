import WeightedDescent
import Theorems.Thm_AlgebraicCurve_Divisor_mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra

local notation "Qbar" => AlgebraicClosure ℚ

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "X" => Analytic.Curve ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "Fa" => xHFunctionFieldBar N Δ

local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false
local notation "input" => (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ι : Qbar →ₐ[ℚ] ℂ)

variable {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

attribute [local instance high] RatFunc.instAlgebraOfPolynomial
open private transpose from WeightedArithmetic

private theorem transpose_no_cusp (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (P Q : Pa) (c : (G).CuspOrbit) (hP : arithmeticPoint N Δ ι P = ofCusp c)
    (z : ℍ) (hQ : arithmeticPoint N Δ ι Q = qG z) :
    letI := (input).snd.snd.snd.fst
    heckeDivHBarTranspose (input).snd.fst (input).snd.snd.fst (Finsupp.single Q 1) P = 0 := by
  have := (input).snd.snd.snd.fst
  have := finite_branch (Δ := Δ) hg
  let := Fintype.ofFinite (Branch N ℓ Δ)
  rw [← Finsupp.mapDomain_apply_of_injective (arithmeticPoint_injective N Δ ι),
    transpose ι hg hs Q z hQ, hP, pointDivisor, correspondencePointDivisor, first_sum hg hs]
  simp only [map_sum, WeilDivisor.pushforward_ofPoint, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b _
  induction b using QuotientGroup.induction_on with
  | H g =>
    rw [branch_mk, heckeSecondProjection_interior hg]
    exact WeilDivisor.coeff_ofPoint_of_ne (by simp)

theorem native_cusp (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (P Q : Pa) (hP : IsArithmeticCusp N Δ P)
    (hQ : Q ∈ (native N ℓ Δ (Finsupp.single P 1)).support) :
    IsArithmeticCusp N Δ Q := by
  let ι : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨c,hc⟩ := (isArithmeticCusp_iff N Δ ι P).mp hP
  apply (isArithmeticCusp_iff N Δ ι Q).mpr
  cases hz : arithmeticPoint N Δ ι Q with
  | ofCusp d => exact ⟨d,rfl⟩
  | ofQuotient q =>
    obtain ⟨z,rfl⟩ := Quotient.exists_rep q
    let α := heckeAlphaHBar Qbar N Δ ℓ
    let β := heckeBetaHBar Qbar N Δ ℓ
    have := (input).snd.snd.snd.fst
    have ha := (input).snd.snd.snd.snd.fst
    obtain ⟨w, hwα, _⟩ := exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar
      N Δ hg (heckeDiamondInputsHAll N Δ)
    have heq : w.toAlgHom.comp α = β := AlgHom.ext hwα
    have hwfin := finiteAlong_of_surjective w.toAlgHom w.surjective
    have hb : FiniteAlong Qbar β := heq ▸ finiteAlong_comp α w.toAlgHom ha hwfin
    have h := (AlgebraicCurve.Divisor.mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single
      β α (input).snd.snd.fst (input).snd.fst hb ha P Q).2.mp hQ
    exact (Finsupp.mem_support_iff.mp h (transpose_no_cusp ι hg hs P Q c hc z hz)).elim

/-- The arithmetic Hecke operator sends a cusp to a divisor supported over infinity. -/
theorem onPoints_cusp {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x y : Pt) (hx : R.OverInfinity J x)
    (hy : y ∈ (onPoints R ℓ (Finsupp.single x 1)).support) : R.OverInfinity J y := by
  obtain ⟨P,rfl⟩ := R.points.surjective x
  obtain ⟨Q,rfl⟩ := R.points.surjective y
  rw [R.overInfinity_iff] at hx ⊢
  apply native_cusp hg hs P Q hx
  rw [Finsupp.mem_support_iff] at hy ⊢
  change Finsupp.mapDomain R.points (native N ℓ Δ
    (Finsupp.mapDomain R.points.symm (Finsupp.single (R.points P) 1))) (R.points Q) ≠ 0 at hy
  rwa [Finsupp.mapDomain_single, R.points.symm_apply_apply,
    Finsupp.mapDomain_apply_of_injective R.points.injective] at hy

end Paper60.Weighted
