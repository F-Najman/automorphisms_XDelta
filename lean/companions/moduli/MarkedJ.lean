import MarkedTensor
import Theorems.Thm_AlgebraicCurve_CurveModel_exists_finite_flat_hom_of_algHom
import Theorems.Thm_AlgebraicCurve_RationalFunctionField_eq_placeInfty_of_ord_X_neg
import Theorems.Thm_AlgebraicCurve_RationalFunctionField_ord_placeInfty_X
import Theorems.Thm_AlgebraicCurve_finiteDimensional_adjoin_of_transcendental
import Theorems.Thm_ModularCurve_transcendental_jqModC
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.Descent Paper60.OggPort ModularCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Classical

noncomputable section

namespace Paper60.Arithmetic

local notation "Qbar" => AlgebraicClosure ℚ

set_option quotPrecheck false
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)

local notation "K" => ↥(twistedInvariants N Δ κ)

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

private theorem trans_down {L E : Type} [Field L] [Field E] [Algebra ℚ L] [Algebra Qbar E]
    (f : L →+* E) (x : L) (h : Transcendental Qbar (f x)) : Transcendental ℚ x :=
  fun hx => h (IsAlgebraic.ringHom_of_comp_eq (algebraMap ℚ Qbar) f hx
    (algebraMap ℚ Qbar).injective (Subsingleton.elim _ _))

theorem rationalJ_transcendental : Transcendental ℚ (rationalJ N Δ κ) := by
  refine trans_down (E := LaurentSeries Qbar) ((xHFunctionFieldBar N Δ).val.toRingHom.comp
    (twistedInvariants N Δ κ).subtype) _ ?_
  change Transcendental Qbar (arithmeticJ N Δ : LaurentSeries Qbar)
  rw [arithmeticJ_eq]
  exact transcendental_jqModC _

/-- The inclusion of the rational j-line, keeping the original coordinate. -/
def jField : RatFunc ℚ →ₐ[ℚ] K :=
  (IntermediateField.adjoin ℚ {rationalJ N Δ κ}).val.comp
    (RatFunc.algEquivOfTranscendental _ (rationalJ_transcendental N Δ κ)).toAlgHom

theorem jField_X : jField N Δ κ RatFunc.X = rationalJ N Δ κ :=
  RatFunc.algEquivOfTranscendental_X _ (rationalJ_transcendental N Δ κ)

theorem jField_finite : FiniteAlong ℚ (jField N Δ κ) := by
  obtain ⟨x, _, hx⟩ := twisted_generator N Δ κ
  have hd := finiteDimensional_adjoin_of_transcendental x (rationalJ_transcendental N Δ κ)
  let e := RatFunc.algEquivOfTranscendental _ (rationalJ_transcendental N Δ κ)
  let := algebraAlong (jField N Δ κ)
  refine Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) ?_
  refine RingHom.ext fun a => ?_
  change (e (e.symm a)).val = a.val
  rw [e.apply_symm_apply]

theorem jField_integral : (jField N Δ κ).toRingHom.IsIntegral := by
  let := algebraAlong (jField N Δ κ)
  have : Module.Finite (RatFunc ℚ) K := jField_finite N Δ κ
  exact algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.of_finite (RatFunc ℚ) K)

/-- The smooth proper model of the rational function field. -/
theorem line_nonempty : Nonempty (CurveModel ℚ (RatFunc ℚ)) := by
  apply CurveModel.nonempty_of_perfectField
  refine ⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩
  rw [RatFunc.adjoin_X]
  refine ⟨⟨{1}, Submodule.eq_top_iff'.mpr fun f => ?_⟩⟩
  rw [Finset.coe_singleton]
  let a : (⊤ : IntermediateField ℚ (RatFunc ℚ)) := ⟨f, trivial⟩
  have h : f = a • (1 : RatFunc ℚ) := (mul_one f).symm
  rw [h]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))

def infinity (L : CurveModel ℚ (RatFunc ℚ)) : closedPoints L.C :=
  L.placeEquiv.symm (RationalFunctionField.placeInfty ℚ)

theorem at_infinity_iff (L : CurveModel ℚ (RatFunc ℚ)) (x : closedPoints L.C) :
    x.val = (infinity L).val ↔ RatFunc.X ∉ (L.placeOfPoint x).toValuationSubring := by
  rw [← Subtype.ext_iff, infinity, ← L.placeEquiv.injective.eq_iff, Equiv.apply_symm_apply,
    CurveModel.placeEquiv_apply, Place.mem_iff_ord_nonneg _ RatFunc.X_ne_zero, not_le]
  constructor
  · intro h
    rw [h, RationalFunctionField.ord_placeInfty_X]
    decide
  · exact RationalFunctionField.eq_placeInfty_of_ord_X_neg _

/-- A finite flat map of curves over the rationals. The equality at the generic point
specifies the map even before passing to closed points. -/
structure JMap (C : CurveModel ℚ K) (L : CurveModel ℚ (RatFunc ℚ)) where
  map : C.C ⟶ L.C
  overBase : map ≫ L.toBase = C.toBase
  finite : IsFinite map
  flat : Flat map
  rank : ∀ x : L.C, map.finrank x = finrankAlong ℚ (jField N Δ κ)
  generic : C.C.fromSpecStalk (genericPoint C.C) ≫ map =
    Spec.map (CommRingCat.ofHom (C.ffEquiv.toRingHom.comp
      ((jField N Δ κ).toRingHom.comp L.ffEquiv.symm.toRingHom))) ≫
        L.C.fromSpecStalk (genericPoint L.C)
  closed : ∀ y : closedPoints C.C, ∃ h : map y.val ∈ closedPoints L.C,
    L.placeOfPoint ⟨map y.val, h⟩ =
      (C.placeOfPoint y).restrictAlong (jField N Δ κ) (jField_integral N Δ κ)

theorem jMap_nonempty (C : CurveModel ℚ K) (L : CurveModel ℚ (RatFunc ℚ)) :
    Nonempty (JMap N Δ κ C L) := by
  obtain ⟨π, h, hfin, hfl, -, hr, hg, hc, -⟩ :=
    L.exists_finite_flat_hom_of_algHom C (jField N Δ κ)
      (jField_integral N Δ κ) (jField_finite N Δ κ)
  exact ⟨⟨π, h, hfin, hfl, hr, hg, hc⟩⟩

end Paper60.Arithmetic
