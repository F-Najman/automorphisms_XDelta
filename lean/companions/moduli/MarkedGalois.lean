import MarkedBaseChange
import Theorems.Thm_AlgebraicCurve_CurveModel_eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange
import Theorems.Thm_AlgebraicCurve_CurveModel_ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace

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

open scoped Pointwise
open GoodReduction NeronModelInfra
open P2MW.S_AlgebraicCurve_CurveModel_eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange.ChartValueUnique

/-- The transformation of the maximal ideal uses the same convention as the action
on functions. -/
theorem move_nonunit {L : Type} [Field L] [Algebra Qbar L] (g : SemilinearAut Qbar L)
    (P : Place Qbar L) (x : L) :
    g • x ∈ (g • P).toValuationSubring.nonunits ↔ x ∈ P.toValuationSubring.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    SemilinearAut.smul_toValuationSubring, show (g • x)⁻¹ = g • x⁻¹ from (map_inv₀ (SemilinearAut.toRingAut g) x).symm, ValuationSubring.smul_mem_pointwise_smul_iff,
    smul_eq_zero_iff_eq]

abbrev specAut (s : Gal) := Spec.map (CommRingCat.ofHom (s : Qbar →+* Qbar))

theorem specAut_base (s : Gal) : specAut s ≫ base = base := by
  rw [specAut, base, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext s.commutes))

namespace RationalCurve

set_option quotPrecheck false
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)

local notation "Fb" => ↥(xHFunctionFieldBar N Δ)

abbrev projection := R.fibre.e ≫ pullback.fst R.model.toBase base

abbrev points : Place Qbar Fb ≃ SchemeHomOver base R.model.toBase := R.fibre.points

/-- On affine charts the Galois action on places really is conjugation of the
coordinates of the point on the rational curve. -/
private theorem action_on_chart (s : Gal)
    (z z' : {q : Spec (CommRingCat.of Qbar) ⟶ R.fibre.model.C //
        q ≫ R.fibre.model.toBase = 𝟙 _})
    (hz' : z'.val ≫ R.projection = specAut s ≫ z.val ≫ R.projection)
    {A : Type} [CommRing A] (i : Spec (CommRingCat.of A) ⟶ R.model.C)
    [IsOpenImmersion i] (β : A →+* Qbar)
    (hz : z.val ≫ R.projection = Spec.map (CommRingCat.ofHom β) ≫ i) :
    cyclotomicDiamondGalois N Δ κ s • R.fibre.model.pointEquivPlace z =
      R.fibre.model.pointEquivPlace z' := by
  let U := i ''ᵁ ⊤
  let c := IsLocalRing.closedPoint Qbar
  have hc : z.val c ∈ R.projection ⁻¹ᵁ U := by
    change (z.val ≫ R.projection) c ∈ U
    rw [hz]
    exact ⟨_, trivial, rfl⟩
  have : Nonempty U.toScheme := ⟨⟨R.projection (z.val c), hc⟩⟩
  have : Nonempty (R.projection ⁻¹ᵁ U).toScheme := ⟨⟨_, hc⟩⟩
  have hβ : z'.val ≫ R.projection =
      Spec.map (CommRingCat.ofHom (s.toRingEquiv.toRingHom.comp β)) ≫ i := by
    rw [hz', hz, ← Category.assoc, specAut, ← Spec.map_comp]
    rfl
  have := R.fibre.iso
  refine CurveModel.eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange
    (algebraMap ℚ Qbar) R.model.toBase i R.fibre.model R.fibre.e R.fibre.overBase
    z' _ hβ _ fun b => ?_
  let t : Γ(R.model.C, U) := (i.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of A)).inv b)
  let a := R.model.ffEquiv.symm (R.model.C.germToFunctionField U t)
  have he := ev_chart R.projection i z.val β hz hc b
  have h := (R.fibre.model.ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
    (R.projection ⁻¹ᵁ U) (R.projection.app U t) z (top_le_preimage z.val _ hc)).2
  change _ - algebraMap Qbar Fb (ev _ _ hc _) ∈ _ at h
  erw [he, R.pull U t] at h
  let g := cyclotomicDiamondGalois N Δ κ s
  have hm := (move_nonunit g (R.fibre.model.pointEquivPlace z)
    (a.val - algebraMap Qbar Fb (β b))).mpr h
  have ha : g • a.val = a.val := a.property s
  rw [smul_sub, ha, SemilinearAut.smul_algebraMap] at hm
  erw [R.pull U t]
  exact hm

/-- The actual action on geometric points, using the given diamond convention. -/
theorem points_galois (s : Gal) (P : Place Qbar Fb) :
    (R.points (cyclotomicDiamondGalois N Δ κ s • P)).val = specAut s ≫ (R.points P).val := by
  let z := R.fibre.model.pointEquivPlace.symm P
  let y : SchemeHomOver base R.model.toBase := ⟨specAut s ≫ (R.points P).val, by
    rw [Category.assoc, (R.points P).property, specAut_base]⟩
  let z' := R.fibre.coordinates.symm y
  have hz' : z'.val ≫ R.projection = specAut s ≫ z.val ≫ R.projection :=
    congrArg Subtype.val (R.fibre.coordinates.apply_symm_apply y)
  let x := z.val ≫ R.projection
  let a := R.model.C.affineOpenCover
  let j := a.idx (x (IsLocalRing.closedPoint Qbar))
  let i := a.f j
  have hi : IsOpenImmersion i := a.map_prop j
  have hr : Set.range x.base ⊆ Set.range i.base := by
    rintro _ ⟨t, rfl⟩
    rw [eq_closedPoint t]
    exact a.covers _
  let β := (Spec.preimage (IsOpenImmersion.lift i x hr)).hom
  have hx : z.val ≫ R.projection = Spec.map (CommRingCat.ofHom β) ≫ i := by
    rw [show CommRingCat.ofHom β = Spec.preimage (IsOpenImmersion.lift i x hr) by rfl,
      Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hg := @action_on_chart N _ Δ κ R s z z' hz' _ _ i hi β hx
  rw [show R.fibre.model.pointEquivPlace z = P from R.fibre.model.pointEquivPlace.apply_symm_apply P] at hg
  rw [hg]
  change ((R.fibre.model.pointEquivPlace.symm (R.fibre.model.pointEquivPlace z')).val ≫
    R.projection) = _
  rw [Equiv.symm_apply_apply]
  exact hz'

end RationalCurve
end Paper60.Arithmetic
