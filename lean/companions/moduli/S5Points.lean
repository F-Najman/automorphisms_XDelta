import S5Iterate

/-! The correspondence identity on geometric points of the smooth curve
over ℚ. All actions are on points, so u^σ is σ ∘ u ∘ σ⁻¹. -/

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

open NeronModelInfra Paper60.Weber
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

/-- Action on the rational model of an automorphism with pullback a. -/
def action (a : Ga) (x : Pt) : Pt := R.points (push a • R.points.symm x)

theorem action_points (a : Ga) (P : Pa) : action R a (R.points P) =
    R.points (push a • P) := by rw [action, R.points.symm_apply_apply]

theorem act_points (σ : Gal) (P : Pa) :
    act R σ (R.points P) = R.points (cyclotomicDiamondGalois N Δ κ σ • P) :=
  Subtype.ext (R.points_galois σ P).symm

theorem conjugate_action (σ : Gal) (a : Ga) :
    act R σ ∘ action R a ∘ act R σ⁻¹ = action R (cyclotomicDiamondConj N Δ κ σ a) := by
  funext x
  obtain ⟨P,rfl⟩ := R.points.surjective x
  simp only [Function.comp_apply, act_points, action_points, push_mark, map_inv, mul_smul]

/-- Equation (4.1) with its original quantifiers. -/
def Correspondence (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (u : Pt → Pt) : Prop :=
  ∀ σ : Gal, levelCyclotomicCharacter N κ σ = primeDiamond hg → ∀ x : Pt,
    onPoints R ℓ (Finsupp.single (u x) 1) =
      Finsupp.mapDomain (act R σ ∘ u ∘ act R σ⁻¹) (onPoints R ℓ (Finsupp.single x 1))

theorem onPoints_single (P : Pa) :
    onPoints R ℓ (Finsupp.single (R.points P) 1) =
      Finsupp.mapDomain R.points (native N ℓ Δ (Finsupp.single P 1)) := by
  change Finsupp.mapDomain R.points (native N ℓ Δ
    (Finsupp.mapDomain R.points.symm (Finsupp.single (R.points P) 1))) = _
  rw [Finsupp.mapDomain_single,R.points.symm_apply_apply]

theorem map_action (a : Ga) (D : AlgebraicCurve.Divisor Qbar Fa) :
    Finsupp.mapDomain (action R a) (Finsupp.mapDomain R.points D) =
      Finsupp.mapDomain R.points (push a • D) := by
  rw [SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f D) (funext (action_points R a))

variable (hg : ¬ ℓ ∣ N)

theorem correspondence_iff (a : Ga) :
    Correspondence R ℓ hg (action R a) ↔
      ∀ σ : Gal, levelCyclotomicCharacter N κ σ = primeDiamond hg → Step ℓ κ σ a := by
  constructor
  · intro h σ hσ P
    have e := h σ hσ (R.points P)
    rw [conjugate_action, action_points, onPoints_single, onPoints_single, map_action] at e
    exact Finsupp.mapDomain_injective R.points.injective e
  · intro h σ hσ x
    obtain ⟨P,rfl⟩ := R.points.surjective x
    rw [conjugate_action, action_points, onPoints_single, onPoints_single, map_action, h σ hσ P]

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

include hs in
theorem cusps (a : Ga) (h : Correspondence R ℓ hg (action R a)) (x : Pt) :
    R.OverInfinity J (action R a x) ↔ R.OverInfinity J x := by
  obtain ⟨σ,hσ⟩ := levelCyclotomicCharacter_surjective N κ (primeDiamond hg)
  obtain ⟨P,rfl⟩ := R.points.surjective x
  rw [action_points, R.overInfinity_iff, R.overInfinity_iff]
  exact ((correspondence_iff R hg a).mp h σ hσ).cusps hg hs hσ P

theorem orders (a : Ga) (h : Correspondence R ℓ hg (action R a))
    (ι : Qbar →ₐ[ℚ] ℂ) (A B : Pair N Δ)
    (he : action R a (moduli R hs J ι A.cls).val = (moduli R hs J ι B.cls).val) :
    B.order = A.order := by
  obtain ⟨σ,hσ⟩ := levelCyclotomicCharacter_surjective N κ (primeDiamond hg)
  obtain ⟨z,hz,⟨p⟩⟩ := pairPoint_spec R hs ι A
  obtain ⟨w,hw,⟨q⟩⟩ := pairPoint_spec R hs ι B
  rw [order_eq hs A p, order_eq hs B q]
  symm
  apply ((correspondence_iff R hg a).mp h σ hσ).orders ι hg hs hσ
    (R.points.symm (pairPoint R hs ι A)) z w hz
  rw [moduli_apply,moduli_apply,action] at he
  rw [← R.points.symm_apply_eq.mpr he.symm]
  exact hw

end Paper60.OneCorrespondence

