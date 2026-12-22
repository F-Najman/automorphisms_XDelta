import MFInclusion
import MFInduces

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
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

/-- The function field embedding for the projection from the geometric fibre. -/
theorem projection_induces :
    Induces (geom R) R.model R.projection (twistedInvariants N Δ κ).subtype := by
  let := R.fibre.iso
  refine generic_of_sections R.projection _ _ (maps_generic R.projection) _ ?_
  intro U hu s
  have : Nonempty U.toScheme := ⟨⟨_,hu⟩⟩
  have : Nonempty (R.projection ⁻¹ᵁ U).toScheme :=
    ⟨⟨genericPoint (geom R).C,R.projection.mem_preimage.mpr
      ((maps_generic R.projection).symm ▸ hu)⟩⟩
  exact ((geom R).ffEquiv.symm_apply_eq.mp (R.pull U s)).symm

/-- The natural map on the curves over the rationals. -/
def rational : Realization R.model S.model (rationalForget κ h) (integral_rat κ h) :=
  (realization R.model S.model _ _ (finite_rat κ h)).some

/-- The natural map of the geometric fibres, with its Fourier pullback. -/
def geometric : Realization (geom R) (geom S) (fourierForget N h) (integral_bar h) :=
  (realization (geom R) (geom S) _ _ (finite_bar h)).some

theorem projection_commutes :
    (geometric h R S).map ≫ S.projection = R.projection ≫ (rational h R S).map := by
  apply ((Induces.iff_eq ((geometric h R S).generic.comp (projection_induces S))
    ((projection_induces R).comp (rational h R S).generic))).mpr
  exact RingHom.ext fun t => (rationalForget_apply h t).symm

/-- The two maps are related by a cartesian square. -/
theorem base_change : IsPullback (geometric h R S).map R.projection S.projection
    (rational h R S).map := by
  refine IsPullback.of_right ?_ (projection_commutes h R S) (geometric_pullback S).flip
  rw [(geometric h R S).overBase, (rational h R S).overBase]
  exact (geometric_pullback R).flip

end Paper60.Forget
