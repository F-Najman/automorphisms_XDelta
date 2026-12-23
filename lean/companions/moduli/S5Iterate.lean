import S5Interior

/-! In the iteration each successor is determined by the original pullback
and the chosen Galois element. No hypothesis about any other automorphism. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.OneCorrespondence

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "Pa" => Place Qbar Fa
local notation "Sa" => SemilinearAut Qbar Fa
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))


variable (ι : Qbar →ₐ[ℚ] ℂ)
variable (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
local notation "D" => pointDivisor N ℓ Δ hg
local notation "T" => divisorOperator N ℓ Δ hg
local notation "ap" => arithmeticPoint N Δ ι

include hs in
theorem Step.iterate {σ : Gal} {a : Ga} (h : Step ℓ κ σ a)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    {u : Analytic.Aut ΓΔ} (hu : AnalyticAutDescends N Δ ι u a) :
    ∃ v, MarkedHecke.IterateIdentity N ℓ Δ hg u v := by
  let c := arithmeticAutGaloisConj N Δ σ
  choose v hv using fun n : ℕ => exists_analyticAutDescends N Δ ι ((c^[n]) a)
  have he (n : ℕ) : Step ℓ κ σ ((c^[n]) a) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.next
  have step (n : ℕ) (x : X) : D (v n x) = WeilDivisor.pushforward (v (n+1)) (D x) := by
    have e := hv (n+1)
    rw [Function.iterate_succ_apply'] at e
    exact (he n).analytic ι hg hs hσ (hv n) e x
  have hd (n : ℕ) (A : WeilDivisor X) :
      T (WeilDivisor.pushforward (v n) A) = WeilDivisor.pushforward (v (n+1)) (T A) := by
    induction A using WeilDivisor.induction_add_ofPoint with
    | zero => simp
    | add_ofPoint A x =>
      simp only [map_add, WeilDivisor.pushforward_ofPoint, divisorOperator_ofPoint, step,
        add_right_cancel_iff]
  refine ⟨v, ?_⟩
  intro n x
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
      analyticAut_eq_of_common_descent N Δ ι hu (hv 0)]
    exact (WeilDivisor.pushforward_ofPoint _ _).symm
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, hd]

include hs in
theorem Step.cusps {σ : Gal} {a : Ga} (h : Step ℓ κ σ a)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (P : Pa) :
    IsArithmeticCusp N Δ (push a • P) ↔ IsArithmeticCusp N Δ P := by
  let e : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨u,hu⟩ := exists_analyticAutDescends N Δ e a
  obtain ⟨v,hv⟩ := h.iterate e hg hs hσ hu
  rw [isArithmeticCusp_iff N Δ e, isArithmeticCusp_iff N Δ e, point_push e hu]
  exact MarkedHecke.preserves_cusps_of_iterateIdentity N ℓ Δ hg u v hv _

include hs in
theorem Step.orders {σ : Gal} {a : Ga} (h : Step ℓ κ σ a)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (P : Pa) (z w : ℍ) (hz : ap P = qG z) (hw : ap (push a • P) = qG w) :
    Nat.card (MulAction.stabilizer G z) = Nat.card (MulAction.stabilizer G w) := by
  obtain ⟨u,hu⟩ := exists_analyticAutDescends N Δ ι a
  obtain ⟨v,hv⟩ := h.iterate ι hg hs hσ hu
  rw [point_push ι hu, hz] at hw
  exact MarkedHecke.preserves_orders_of_iterateIdentity N ℓ Δ hg u v hv z w hw

include hs in
theorem Step.modular {σ : Gal} {a : Ga} (h : Step ℓ κ σ a)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    {u : Analytic.Aut ΓΔ} (hu : AnalyticAutDescends N Δ ι u a) : Analytic.IsModular u := by
  obtain ⟨v,hv⟩ := h.iterate ι hg hs hσ hu
  exact MarkedHecke.modular_of_iterateIdentity N ℓ Δ hg hs u v hv

end Paper60.OneCorrespondence

