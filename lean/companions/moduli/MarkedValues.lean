import MarkedCusps
import FibreDefs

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

open NeronModelInfra
open P2MW.S_AlgebraicCurve_CurveModel_eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange.ChartValueUnique

namespace RationalCurve

set_option quotPrecheck false
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)

local notation "Fb" => ↥(xHFunctionFieldBar N Δ)

/-- Evaluation on the scheme over ℚ by pulling a representative section back
to the given geometric point. -/
def HasJ (x : SchemeHomOver base R.model.toBase) (a : Qbar) : Prop :=
  ∃ (U : R.model.C.Opens) (h : x.val (IsLocalRing.closedPoint Qbar) ∈ U),
    letI : Nonempty U.toScheme := ⟨⟨_, h⟩⟩
    ∃ t : Γ(R.model.C, U),
      R.model.ffEquiv.symm (R.model.C.germToFunctionField U t) = rationalJ N Δ κ ∧
        ev x.val U h t = a

private theorem residue_eq {L : Type} [Field L] [Algebra Qbar L] (P : Place Qbar L) (u : L)
    {a b : Qbar} (ha : u - algebraMap Qbar L a ∈ P.toValuationSubring.nonunits)
    (hb : u - algebraMap Qbar L b ∈ P.toValuationSubring.nonunits) : a = b := by
  have hh := sub_mem hb ha
  rw [sub_sub_sub_cancel_left, ← map_sub, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀] at hh
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap Qbar L).injective).mp
    (hh.resolve_right (not_not.mpr (P.algebraMap_mem' _))))

theorem section_value (P : Place Qbar Fb) (U : R.model.C.Opens) [Nonempty U.toScheme]
    (h : (R.points P).val (IsLocalRing.closedPoint Qbar) ∈ U) (t : Γ(R.model.C, U)) :
    (R.model.ffEquiv.symm (R.model.C.germToFunctionField U t)).val -
        algebraMap Qbar Fb (ev (R.points P).val U h t) ∈ P.toValuationSubring.nonunits := by
  let z := R.fibre.model.pointEquivPlace.symm P
  have hz : z.val (IsLocalRing.closedPoint Qbar) ∈ R.projection ⁻¹ᵁ U := h
  have : Nonempty (R.projection ⁻¹ᵁ U).toScheme := ⟨⟨_, hz⟩⟩
  have hv := (R.fibre.model.ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
    (R.projection ⁻¹ᵁ U) (R.projection.app U t) z (top_le_preimage z.val _ hz)).2
  erw [R.pull U t, show R.fibre.model.pointEquivPlace z = P from
      R.fibre.model.pointEquivPlace.apply_symm_apply _] at hv
  change _ - algebraMap Qbar Fb (ev (z.val ≫ R.projection) U h t) ∈ _
  unfold ev
  rw [RingHom.comp_apply, Scheme.Hom.comp_appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  exact hv

theorem hasJ_iff_residue (P : Place Qbar Fb) (a : Qbar) :
    R.HasJ (R.points P) a ↔
      arithmeticJ N Δ - algebraMap Qbar Fb a ∈ P.toValuationSubring.nonunits := by
  constructor
  · rintro ⟨U, hU, t, ht, rfl⟩
    have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
    have hv := R.section_value P U hU t
    rw [ht] at hv
    exact hv
  · intro ha
    have hm : arithmeticJ N Δ ∈ P.toValuationSubring := by
      simpa only [sub_add_cancel] using add_mem
        (mem_of_mem_nonunits P.toValuationSubring ha) (P.algebraMap_mem' a)
    have h : rationalJ N Δ κ ∈ (R.model.placeOfPoint (R.centre P)).toValuationSubring.toSubring := by
      rw [R.valuation_centre]
      exact hm
    rw [← R.model.range_stalk_eq] at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨U, hU, t, rfl⟩ := R.model.C.presheaf.exists_germ_eq u
    have : Nonempty (U : Scheme) := ⟨⟨_, hU⟩⟩
    change R.model.ffEquiv.symm (algebraMap _ _
      (R.model.C.presheaf.germ U (R.centre P).val hU t)) = rationalJ N Δ κ at hu
    rw [Scheme.algebraMap_germ_eq_germToFunctionField] at hu
    have hv := R.section_value P U hU t
    rw [hu] at hv
    exact ⟨U, hU, t, hu, residue_eq P _ hv ha⟩

theorem jBar_eq : jBar N Δ = arithmeticJ N Δ := Subtype.ext (arithmeticJ_eq N Δ).symm

omit [NeZero N] in
theorem j_ne_constant (a : Qbar) : arithmeticJ N Δ ≠ algebraMap Qbar Fb a := by
  intro h
  have he : jqModC Qbar = algebraMap Qbar (LaurentSeries Qbar) a :=
    (arithmeticJ_eq N Δ).symm.trans (congrArg Subtype.val h)
  exact transcendental_jqModC _ (he.symm ▸ isAlgebraic_algebraMap (R := Qbar) a)

/-- Compatibility with the exact predicate used to describe finite marked fibres.
All values, including 0 and 1728, have the same formula. -/
theorem hasJ_iff_isOver (P : Place Qbar Fb) (a : Qbar) :
    R.HasJ (R.points P) a ↔ IsOver N Δ a P := by
  have hn := sub_ne_zero.mpr (j_ne_constant (N := N) (Δ := Δ) a)
  rw [hasJ_iff_residue, ValuationSubring.mem_nonunits_iff_or, or_iff_right hn,
    P.mem_iff_ord_nonneg (inv_ne_zero hn), P.ord_inv, not_le, neg_lt_zero, IsOver, jBar_eq]

def finiteFibre (a : Qbar) : PlaceOver N Δ a ≃
    {x : SchemeHomOver base R.model.toBase // R.HasJ x a} :=
  R.points.subtypeEquiv (fun P => (R.hasJ_iff_isOver P a).symm)

theorem isOver_galois (s : Gal) (P : Place Qbar Fb) (a : Qbar) :
    IsOver N Δ (s a) (cyclotomicDiamondGalois N Δ κ s • P) ↔ IsOver N Δ a P := by
  let g := cyclotomicDiamondGalois N Δ κ s
  have hg : g • arithmeticJ N Δ = arithmeticJ N Δ := arithmeticJ_fixed N Δ κ s
  have ho := SemilinearAut.ord_smul g P (arithmeticJ N Δ - algebraMap Qbar Fb a)
  rw [smul_sub, hg, SemilinearAut.smul_algebraMap] at ho
  unfold IsOver
  rw [jBar_eq]
  exact iff_of_eq (congrArg (0 < ·) ho)

end RationalCurve
end Paper60.Arithmetic
