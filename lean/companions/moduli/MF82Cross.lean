import MF82Factors
import CMVanishing

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "K" d:max => ↥(twistedInvariants N d κ)

open Paper60.CMComparison GoodReductionJacobian
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel (B Δ)
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "H" => Deck.group N Δ Δ'
local notation "Ga" => ((B Δ) ≃ₐ[Qbar] (B Δ))

open Images
variable (R : RationalCurve N Δ κ)

/-- Both abelian subvarieties exist on the marked geometric Jacobian. -/
theorem exists_factors (Δ' : Subgroup (ZMod N)ˣ) :
    ∃ I : PicModel (B Δ), I.C = R.fibre.model ∧
      Nonempty (Factor I.fourier (Images.norm N Δ Δ')) ∧
      Nonempty (Factor I.fourier (complement N Δ Δ')) := by
  obtain ⟨I,h⟩ := marked_jacobian R
  exact ⟨I, h, (norm_algebraic I Δ').factor, (complement_algebraic I Δ').factor⟩

/-- Lemma 8.2(a). Here the first factor is the image of pullback
by `Images.pullback_range_eq_norm_range`. The second is the complementary
factor for the action of the deck group. -/
def CrossVanishes (Δ' : Subgroup (ZMod N)ˣ) : Prop :=
  ∃ I : PicModel (B Δ), I.C = R.fibre.model ∧
    ∃ (C : Factor I.fourier (Images.norm N Δ Δ'))
      (D : Factor I.fourier (complement N Δ Δ')), C.NoMaps D

section Hom
variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of Qbar)}
  {L : RelativeGroupLaw Qbar f} {E : JacobianPoints Δ L}
  {c d u : AddMonoid.End (JH N Δ)}
  {C : Factor E c} {D : Factor E d}

omit [NeZero N] in
/-- Compose an inclusion, a geometric endomorphism, and the map onto the other factor. -/
theorem cross_zero (h : C.NoMaps D) (hu : E.Algebraic u) (x : JH N Δ) :
    d (u (c x)) = 0 := by
  obtain ⟨a, ha, act⟩ := hu
  let r := compPt (compPt C.incl a) D.onto
  have hr : r = D.law.one C.b := h r (Respects.comp D.onto_add (Respects.comp ha C.incl_add))
  let t := compPt (E.pts x) C.onto
  have eq : compPt t r = D.law.one (𝟙 _) := by
    rw [hr]
    exact D.law.one_natural _ _ t.1 t.2
  apply E.pts.injective
  change compPt (compPt (E.pts x) C.onto) (compPt (compPt C.incl a) D.onto) = _ at eq
  rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, C.act, act] at eq
  rw [← D.act, eq, Respects.one D.incl_add, E.one]

end Hom

theorem CrossVanishes.vanish {R : RationalCurve N Δ κ} (hv : CrossVanishes R Δ')
    (a : (B Δ) ≃ₐ[Qbar] (B Δ)) (x : JH N Δ) :
    complement N Δ Δ' (move a (Images.norm N Δ Δ' x)) = 0 := by
  obtain ⟨I, _, C, D, h⟩ := hv
  exact cross_zero h (move_algebraic I a) x

#print axioms exists_factors
#print axioms CrossVanishes.vanish

end Paper60.Forget
