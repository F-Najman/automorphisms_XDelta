import MarkedCentres
import MarkedJ

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.Descent Paper60.OggPort ModularCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Classical

noncomputable section

namespace Paper60.Arithmetic

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

open Paper60.OggHecke NeronModelInfra
open Subgroup Subgroup.CompactifiedQuotient

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

namespace RationalCurve

set_option quotPrecheck false
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)

local notation "Fb" => ↥(xHFunctionFieldBar N Δ)

variable {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

/-- The scheme-theoretic point lies over the closed point at infinity. -/
def OverInfinity (x : SchemeHomOver base R.model.toBase) : Prop :=
  (x.val ≫ J.map) (IsLocalRing.closedPoint Qbar) = (infinity L).val

theorem overInfinity_iff (P : Place Qbar Fb) :
    R.OverInfinity J (R.points P) ↔ IsArithmeticCusp N Δ P := by
  obtain ⟨h, he⟩ := J.closed (R.centre P)
  let y : closedPoints L.C := ⟨J.map (R.centre P).val, h⟩
  change y.val = (infinity L).val ↔ _
  rw [at_infinity_iff]
  change RatFunc.X ∉ (L.placeOfPoint ⟨_, h⟩).toValuationSubring ↔ _
  rw [he]
  change jField N Δ κ RatFunc.X ∉
    (R.model.placeOfPoint (R.centre P)).toValuationSubring ↔ _
  rw [jField_X, R.valuation_centre]
  rfl

theorem overInfinity_galois (s : Gal) (x : SchemeHomOver base R.model.toBase) :
    R.OverInfinity J ⟨specAut s ≫ x.val, by
      rw [Category.assoc, x.property, specAut_base]⟩ ↔ R.OverInfinity J x := by
  unfold OverInfinity
  dsimp only
  rw [Category.assoc, Scheme.Hom.comp_apply (specAut s),
    Subsingleton.elim (specAut s (IsLocalRing.closedPoint Qbar)) (IsLocalRing.closedPoint Qbar)]

include R J in
theorem cusp_galois (s : Gal) (P : Place Qbar Fb) :
    IsArithmeticCusp N Δ (cyclotomicDiamondGalois N Δ κ s • P) ↔ IsArithmeticCusp N Δ P := by
  rw [← R.overInfinity_iff J, ← R.overInfinity_iff J]
  have h : R.points (cyclotomicDiamondGalois N Δ κ s • P) =
      ⟨specAut s ≫ (R.points P).val, by
        rw [Category.assoc, (R.points P).property, specAut_base]⟩ :=
    Subtype.ext (R.points_galois s P)
  rw [h, R.overInfinity_galois]

/-- Every geometric point over infinity comes from exactly one analytic cusp. -/
def cusps (ι : Qbar →ₐ[ℚ] ℂ) :
    (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit ≃
      {x : SchemeHomOver base R.model.toBase // R.OverInfinity J x} :=
  (arithmeticCuspEquiv N Δ ι).trans
    (R.points.subtypeEquiv (fun P => (R.overInfinity_iff J P).symm))

theorem cusp_apply (ι : Qbar →ₐ[ℚ] ℂ)
    (c : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit) :
    (R.cusps J ι c).val = R.points (cuspPlace N Δ ι c) := rfl

end RationalCurve
end Paper60.Arithmetic
