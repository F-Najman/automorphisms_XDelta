import MFStatements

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
variable (h : Δ ≤ Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)

local notation "Pt" A:max => SchemeHomOver Arithmetic.base (A).model.toBase
local notation "geom" A:max => (A).fibre.model

open MarkedCurve Weber

theorem forgetPoint_eq (x : Pt R) :
    forgetPoint h R S x = pointMap h R S (integral_bar h) x :=
  Subtype.ext (pointMap_val h R S x).symm

theorem forget_degree (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    finrankAlong Qbar (fourierForget N h) = Δ.relIndex Δ' := by
  let f := fourierForget N h
  have he : finrankAlong Qbar f = Module.finrank f.fieldRange (B Δ) := by
    let := algebraAlong f
    change Module.finrank (B Δ') (B Δ) = _
    exact Algebra.finrank_eq_of_equiv_equiv f.equivFieldRange.toRingEquiv (RingEquiv.refl _)
      (RingHom.ext fun x => rfl)
  rw [he, show f = fourierForget N h from rfl, ← Deck.fixedField_eq,
    ← Deck.card_group hs]
  let := Fintype.ofFinite (Deck.group N Δ Δ')
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card (Deck.group N Δ Δ') (B Δ)

include R S in
theorem rational_degree :
    finrankAlong ℚ (rationalForget κ h) = finrankAlong Qbar (fourierForget N h) := by
  let y := genericPoint (geom S).C
  exact ((rational h R S).rank (S.projection y)).symm.trans
    ((rank_eq h R S y).symm.trans ((geometric h R S).rank y))

theorem liesOver_iff (u : CurveAut R) (v : CurveAut S) :
    LiesOver h R S u v ↔ ∀ f : B Δ', pull R u (fourierForget N h f) =
      fourierForget N h (pull S v f) :=
  square_iff h R S u v

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

theorem forgetful (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L) (J' : JMap N Δ' κ S.model L)
    (ι : Qbar →ₐ[ℚ] ℂ) : Forgetful h R S hs J J' ι := by
  refine ⟨(rational h R S).finite, (rational h R S).flat, fun y => ?_,
    respects_j h R S J J', base_change h R S, (geometric h R S).generic,
    fun y => ((geometric h R S).rank y).trans (forget_degree h hs),
    fun x => ?_, fun x => ?_, fun a => ?_, liesOver_iff h R S⟩
  · rw [(rational h R S).rank, rational_degree h R S, forget_degree h hs]
  · rw [forgetPoint_eq]
    exact Mark.overInfinity_pointMap_iff h R S J J' _ x
  · rw [forgetPoint_eq]
    exact Mark.realize_pointMap h R S _ ι x
  · rw [forgetPoint_eq]
    exact Mark.pointMap_moduli h R S J J' _ hs ι a

end Paper60.Forget
