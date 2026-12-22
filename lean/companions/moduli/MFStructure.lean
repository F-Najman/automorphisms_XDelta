import MFAction
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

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

theorem rank_eq (y : (geom S).C) :
    (geometric h R S).map.finrank y = (rational h R S).map.finrank (S.projection y) := by
  have := (rational h R S).flat
  have := (rational h R S).finite
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ (base_change h R S).flip y

theorem etale_rat (he : Etale (geometric h R S).map) :
    Etale (rational h R S).map := by
  let := S.fibre.iso
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (base_change h R S) ?_ he
  exact ⟨⟨inferInstanceAs (Surjective S.projection), inferInstanceAs (Flat S.projection)⟩,
    inferInstanceAs (QuasiCompact S.projection)⟩

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (J' : JMap N Δ' κ S.model L)

theorem respects_j : (rational h R S).map ≫ J'.map = J.map := by
  have hJ : Induces R.model L J.map (jField N Δ κ).toRingHom := J.generic
  have hJ' : Induces S.model L J'.map (jField N Δ' κ).toRingHom := J'.generic
  refine (Induces.iff_eq ((rational h R S).generic.comp hJ') hJ).mpr ?_
  have he : (rationalForget κ h).comp (jField N Δ' κ) = jField N Δ κ := by
    ext
    rw [AlgHom.comp_apply,jField_X,jField_X,rationalForget_j]
  exact congrArg AlgHom.toRingHom he

theorem identity : (rational le_rfl R R).map = 𝟙 _ := by
  apply (Induces.iff_eq (rational le_rfl R R).generic (Induces.id _)).mpr
  refine RingHom.ext fun t => Subtype.ext ?_
  change (rationalForget κ le_rfl t).val = t.val
  rw [rationalForget_apply]
  apply Subtype.ext
  exact fourierForget_coe _ _ t.val

theorem composition {Δ'' : Subgroup (ZMod N)ˣ} (i : Δ' ≤ Δ'')
    (T : RationalCurve N Δ'' κ) :
    (rational h R S).map ≫ (rational i S T).map = (rational (h.trans i) R T).map := by
  apply (Induces.iff_eq ((rational h R S).generic.comp (rational i S T).generic)
    (rational (h.trans i) R T).generic).mpr
  refine RingHom.ext fun t => Subtype.ext ?_
  change (rationalForget κ h (rationalForget κ i t)).val =
    (rationalForget κ (h.trans i) t).val
  simp only [rationalForget_apply]
  apply Subtype.ext
  rw [fourierForget_coe,fourierForget_coe,fourierForget_coe]

end Paper60.Forget
