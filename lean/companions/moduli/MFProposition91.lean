import MFFunction
import MFEtale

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

open Paper60.Level63 MarkedCurve Marked91 Paper60.Level63.Arithmetic
variable {κ : CyclotomicField 63 ℚ →ₐ[ℚ] Qbar}
    (X : RationalCurve 63 delta63 κ) (Y : RationalCurve 63 ⊤ κ)
    (ι : Qbar →ₐ[ℚ] ℂ) (d : (ZMod 63)ˣ)

theorem etale63 : Etale (geometric le_top X Y).map := by
  let f := geometric le_top X Y
  have := f.finite
  have := f.flat
  have := f.fp
  exact Y.fibre.model.etale_of_ramificationIndexAlong_eq_one X.fibre.model _
    (integral_bar le_top) f.map f.generic f.closed fourierForget_unramified_double.2

theorem two_lifts (v : CurveAut Y) :
    Nat.card {u : CurveAut X // LiesOver le_top X Y u v} = 2 := by
  simp only [liesOver_iff]
  exact Marked91.card_lifts X Y v

theorem proposition91 (hd : d ∉ delta63) : Proposition91 ι X Y d := by
  have he := etale63 X Y
  refine ⟨genusX,genusY,(rational le_top X Y).finite,etale_rat le_top X Y he,
    fun y => ?_, (geometric le_top X Y).finite, he, fun y => ?_,
    orderOf_diamond X d hd, central_diamond X d, ⟨Marked91.quotientEquiv X Y ι d hd,?_⟩,
    Marked91.base_structure Y, two_lifts X Y, Marked91.card_X X, Marked91.card_Y Y,
    Marked91.modular_X X ι, Marked91.modular_Y Y ι⟩
  · rw [(rational le_top X Y).rank, rational_degree le_top X Y]
    exact fourierForget_unramified_double.1
  · rw [(geometric le_top X Y).rank]
    exact fourierForget_unramified_double.1
  · intro u v
    rw [Marked91.quotientEquiv_mk, Marked91.restrict_eq_iff, liesOver_iff]

#print axioms proposition91

end Paper60.Forget
