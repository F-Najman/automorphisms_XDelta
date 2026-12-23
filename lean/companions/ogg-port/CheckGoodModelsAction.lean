import CheckGoodModels
import CheckSpecializationInjective

/-!
# Specialization on integral points of the Fourier curve and its Jacobian

A geometric function-field automorphism acts on integral points by the
valuative criterion. The two restriction formulas identify its action on
both geometric fibres. This gives permutations of valuation-ring points.
No extension of automorphisms as morphisms of the integral schemes is assumed.
-/

noncomputable section

namespace Paper60.OggPort.GoodReduction

open CategoryTheory AlgebraicGeometry AlgebraicCurve ModularCurve IsLocalRing
open NeronModelInfra Paper60.Specialization

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 400000

local notation "Qbar" => AlgebraicClosure ℚ
local notation "sp(" i ")" => Spec.map (CommRingCat.ofHom (i))

variable {M ℓ : ℕ} {H : Subgroup (ZMod M)ˣ} {A : ValuationSubring Qbar}

section Lifts

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of (R ℓ))}
  (hp : IsProper p) (ρ : R ℓ →+* ↥A) (hρ : A.subtype.comp ρ = algebraMap (R ℓ) Qbar)

private def extend : SchemeHomOver (generic ℓ) p ≃ SchemeHomOver sp(ρ) p where
  toFun x := (unique_extension hp ρ hρ x).choose
  invFun a := ⟨sp(A.subtype) ≫ a.1, by
    rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ]⟩
  left_inv x := Subtype.ext (unique_extension hp ρ hρ x).choose_spec.1
  right_inv a := by
    apply (unique_extension hp ρ hρ _).choose_spec.2 a rfl |>.symm

private theorem extend_generic (x : SchemeHomOver (generic ℓ) p) :
    sp(A.subtype) ≫ (extend hp ρ hρ x).1 = x.1 :=
  (unique_extension hp ρ hρ x).choose_spec.1

end Lifts

private def action {α β G : Type} [Group G] [MulAction G α] (e : α ≃ β) :
    G →* Equiv.Perm β :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G α)

private theorem action_apply {α β G : Type} [Group G] [MulAction G α] (e : α ≃ β)
    (σ : G) (x : α) : action e σ (e x) = e (σ • x) := by
  change e (σ • e.symm (e x)) = _
  rw [Equiv.symm_apply_apply]

namespace Models

variable [Fact ℓ.Prime] (D : Models M H ℓ) (hA : A.LiesOverPrime ℓ)

attribute [local instance] ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat

local notation "S" => D.specialize A hA
local notation "Fa" => xHFunctionFieldBar M H
local notation "Aut" => (Fa ≃ₐ[Qbar] Fa)
local notation "Γ" => CohCarrier.GammaH M H

/-- All valuation-ring points of the curve, parametrized by generic places. -/
def curvePoints :
    Place Qbar Fa ≃ SchemeHomOver sp((S).ρ) (c M H ℓ) :=
  D.η.points.trans (extend D.proper (S).ρ (S).overBase)

/-- All valuation-ring points of the abelian scheme, parametrized by classes. -/
def jacobianPoints :
    JH M H ≃ SchemeHomOver sp((S).ρ) D.jac.f :=
  D.jac.pts.trans (extend D.jac.abelian.proper (S).ρ (S).overBase)

theorem curvePoints_restrictions (P : Place Qbar Fa) :
    sp(A.subtype) ≫ (D.curvePoints hA P).1 = (D.η.points P).1 ∧
    sp(residue ↥A) ≫ (D.curvePoints hA P).1 =
      ((S).fibre.points (placeReductionQExpModL (S).inputs P)).1 := by
  obtain ⟨a, ha, hs⟩ := (D.lift_place hA P).exists
  have he : D.curvePoints hA P = a :=
    (unique_extension D.proper (S).ρ (S).overBase (D.η.points P)).unique
      (extend_generic D.proper (S).ρ (S).overBase _) ha
  exact he.symm ▸ And.intro ha hs

theorem jacobianPoints_restrictions (z : JH M H) :
    sp(A.subtype) ≫ (D.jacobianPoints hA z).1 = (D.jac.pts z).1 ∧
    sp(residue ↥A) ≫ (D.jacobianPoints hA z).1 = ((S).pts (reductionQExpModL A Γ z)).1 := by
  obtain ⟨a, ha, hs⟩ := (D.lift_class hA z).exists
  have he : D.jacobianPoints hA z = a :=
    (unique_extension D.jac.abelian.proper (S).ρ (S).overBase (D.jac.pts z)).unique
      (extend_generic D.jac.abelian.proper (S).ρ (S).overBase _) ha
  exact he.symm ▸ And.intro ha hs

/-- The action on integral points induced from the action on places. -/
def curveAction : Aut →* Equiv.Perm (SchemeHomOver sp((S).ρ) (c M H ℓ)) :=
  action (D.curvePoints hA)

/-- The action on integral points of the abelian scheme induced from Pic⁰. -/
def jacobianAction : Aut →* Equiv.Perm (SchemeHomOver sp((S).ρ) D.jac.f) :=
  action (D.jacobianPoints hA)

variable [NeZero M] (hℓ : ¬ ℓ ∣ M) (hg : 2 ≤ Analytic.genus (gammaDelta M H))

include hg in
/-- The injective specialization simultaneously computes the two reductions
of the actions on the curve and the Jacobian. -/
theorem integral_actions :
    let ρ := specialization M H hℓ A hA (by rw [genusFF_eq_analyticGenus]; omega)
    Function.Injective ρ ∧
    (∀ (σ : Aut) (P : Place Qbar Fa),
      let a := D.curveAction hA σ (D.curvePoints hA P)
      sp(A.subtype) ≫ a.1 = (D.η.points (σ • P)).1 ∧
      sp(residue ↥A) ≫ a.1 = ((S).fibre.points (ρ σ • placeReductionQExpModL (S).inputs P)).1) ∧
    (∀ (σ : Aut) (z : JH M H),
      let a := D.jacobianAction hA σ (D.jacobianPoints hA z)
      sp(A.subtype) ≫ a.1 = (D.jac.pts (σ • z)).1 ∧
      sp(residue ↥A) ≫ a.1 = ((S).pts (ρ σ • reductionQExpModL A Γ z)).1) := by
  have hpos : 0 < genusFF Qbar Fa := by rw [genusFF_eq_analyticGenus]; omega
  refine ⟨specialization_injective M H hℓ A hA hg, ?_, ?_⟩
  · intro σ P
    have h := D.curvePoints_restrictions hA (σ • P)
    rw [specialization_place M H hℓ A hA hpos (S).inputs σ P] at h
    simpa only [curveAction, action_apply] using h
  · intro σ z
    have h := D.jacobianPoints_restrictions hA (σ • z)
    rw [specialization_pic0 M H hℓ A hA hpos σ z] at h
    simpa only [jacobianAction, action_apply] using h

include hℓ hg in
/-- In genus at least two the reductions of the integral Jacobian points
already distinguish the geometric automorphisms. -/
theorem jacobian_reductions_injective :
    Function.Injective (fun σ : Aut => fun a : SchemeHomOver sp((S).ρ) D.jac.f =>
      sp(residue ↥A) ≫ (D.jacobianAction hA σ a).1) := by
  intro σ τ heq
  apply mul_inv_eq_one.mp
  apply eq_one_of_reduction_fixed M H hℓ A hA hg
  intro z
  have h := congrFun heq (D.jacobianPoints hA (τ⁻¹ • z))
  simp only [jacobianAction, action_apply, ← mul_smul, mul_inv_cancel, one_smul] at h
  rw [(D.jacobianPoints_restrictions hA _).2, (D.jacobianPoints_restrictions hA _).2] at h
  exact (S).pts.injective (Subtype.ext h)

#print axioms curvePoints_restrictions
#print axioms jacobianPoints_restrictions
#print axioms integral_actions
#print axioms jacobian_reductions_injective

end Models

end Paper60.OggPort.GoodReduction
