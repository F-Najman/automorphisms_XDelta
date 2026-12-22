import MarkedGalois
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

open NeronModelInfra
namespace RationalCurve

set_option quotPrecheck false
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)

local notation "Fb" => ↥(xHFunctionFieldBar N Δ)

/-- The centre of a geometric point on the rational curve is a closed point. -/
def centre (P : Place Qbar Fb) : closedPoints R.model.C := by
  let z := R.fibre.model.pointEquivPlace.symm P
  let x := pointEquivClosedPoint R.fibre.model.toBase z
  have hb : IsIntegralHom base :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have := R.fibre.iso
  have hp : IsIntegralHom R.projection := by unfold projection; infer_instance
  have := IsIntegralHom.iff_universallyClosed_and_isAffineHom.mp hp |>.1
  refine ⟨R.projection x.val, ?_⟩
  have hx := R.projection.isClosedMap {x.val} x.property
  rwa [Set.image_singleton] at hx

theorem centre_apply (P : Place Qbar Fb) :
    (R.centre P).val = (R.points P).val (IsLocalRing.closedPoint Qbar) := rfl

/-- A proper valuation overring of a discrete valuation ring equals that ring. -/
private theorem valuation_eq {k L : Type} [Field k] [Field L] [Algebra k L] (v : Place k L)
    (W : ValuationSubring L) (h : v.toValuationSubring ≤ W) (hne : W ≠ ⊤) :
    v.toValuationSubring = W := by
  have hw := ValuationSubring.ofPrime_idealOfLE _ _ h
  set I := v.toValuationSubring.idealOfLE W h
  have hi : I ≠ ⊥ := by
    intro ht
    apply hne
    rw [← hw]
    generalize_proofs
    exact (show ∀ (J : Ideal v.toValuationSubring) [J.IsPrime], J = ⊥ →
      v.toValuationSubring.ofPrime J = ⊤ from by
        intro J _ hJ; subst J; exact ValuationSubring.ofPrime_bot _) I ht
  have he : I = IsLocalRing.maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hi)
  rw [← hw]
  exact (show ∀ (J : Ideal v.toValuationSubring) [J.IsPrime],
    J = IsLocalRing.maximalIdeal _ → v.toValuationSubring = v.toValuationSubring.ofPrime J
    from by intro J _ hJ; subst J; exact (ValuationSubring.ofPrime_top _).symm) I he

/-- Comparison of local rings in the fixed field. The tensor identity shows that
restriction to rational functions cannot yield a trivial valuation. -/
theorem valuation_centre (P : Place Qbar Fb) :
    (R.model.placeOfPoint (R.centre P)).toValuationSubring =
      P.toValuationSubring.comap (twistedInvariants N Δ κ).subtype := by
  apply valuation_eq
  · intro f hf
    change f ∈ (R.model.placeOfPoint (R.centre P)).toValuationSubring.toSubring at hf
    rw [← R.model.range_stalk_eq] at hf
    obtain ⟨a, ha⟩ := hf
    obtain ⟨U, hU, t, rfl⟩ := R.model.C.presheaf.exists_germ_eq a
    have : Nonempty (U : Scheme) := ⟨⟨_, hU⟩⟩
    change R.model.ffEquiv.symm (algebraMap _ _
      (R.model.C.presheaf.germ U (R.centre P).val hU t)) = f at ha
    rw [Scheme.algebraMap_germ_eq_germToFunctionField] at ha
    let z := R.fibre.model.pointEquivPlace.symm P
    have hz : z.val (IsLocalRing.closedPoint Qbar) ∈ R.projection ⁻¹ᵁ U := hU
    have : Nonempty (R.projection ⁻¹ᵁ U).toScheme := ⟨⟨_, hz⟩⟩
    have hv := (R.fibre.model.ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
      (R.projection ⁻¹ᵁ U) (R.projection.app U t) z
      (P2MW.S_AlgebraicCurve_CurveModel_eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange.ChartValueUnique.top_le_preimage z.val _ hz)).1
    erw [R.pull U t, ha, show R.fibre.model.pointEquivPlace z = P from
      R.fibre.model.pointEquivPlace.apply_symm_apply _] at hv
    exact hv
  · intro h
    obtain ⟨-, T, ht⟩ := twisted_tensor N Δ κ
    apply P.ne_top'
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨u, rfl⟩ := T.surjective x
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul c t =>
      have hh : t.val ∈ P.toValuationSubring :=
        ValuationSubring.mem_comap.mp (h ▸ ValuationSubring.mem_top t)
      rw [show c ⊗ₜ[ℚ] t = c • ((1 : Qbar) ⊗ₜ[ℚ] t) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, ht, Algebra.smul_def]
      exact mul_mem (P.algebraMap_mem' c) hh

end RationalCurve
end Paper60.Arithmetic
