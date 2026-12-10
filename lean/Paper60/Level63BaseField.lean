import Paper60.Level63ExactOrder
import Paper60.Level63Elkies
import Paper60.Level63Criteria

/-! # The meromorphic function field of `X₀(63)` and its degree-48 pencil

Inputs for the upper bound `#Aut(X₀(63)) ≤ 48` in Proposition 9.1. The explicit degree-six
pencil parameter of the exceptional cover is invariant under all 96 automorphisms, hence
under the deck involution, so it descends to a function on `X₀(63)`. The rational field it
generates has index 48 in the function field of `X₀(63)`, and the extension is Galois:
the 48 descended automorphisms fix it. Since the cover is unramified, orders of
functions on `X₀(63)` agree with the orders of their pullbacks. -/

namespace Paper60.Level63.Base

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

noncomputable section

local instance : CompactSpace BaseCurve :=
  (CongruenceSubgroup.Gamma0 63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType BaseCurve :=
  (CongruenceSubgroup.Gamma0 63).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
local instance : CompactSpace CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The algebraic genus of the meromorphic function field of `X₀(63)` is five. -/
theorem baseField_genus : TauCeti.genus ℂ BaseField = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := BaseCurve)).trans gamma0_63_genus)

theorem baseField_isFunctionField : IsFunctionField ℂ BaseField :=
  MeromorphicFunction.isFunctionField

instance finiteBaseFieldAut : Finite (BaseField ≃ₐ[ℂ] BaseField) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [baseField_genus]; decide)

instance finiteBaseAut : Finite BaseAut :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := BaseCurve) (Y := BaseCurve)).injective

theorem card_baseFieldAut : Nat.card (BaseField ≃ₐ[ℂ] BaseField) = Nat.card BaseAut :=
  (Nat.card_congr (MeromorphicComparison.comapEquiv (X := BaseCurve) (Y := BaseCurve))).symm

/-! ### Orders along the unramified cover -/

theorem order_pullback (x : CoverCurve) (f : BaseField) :
    order x (pullback f) = order (level63Forgetful x) f := by
  simpa only [pullback, comapₐ_apply, order_apply, level63Forgetful_unramified,
    Nat.cast_one, mul_one] using
    meromorphicOrderAt_finitePart_comap level63Forgetful level63Forgetful.holomorphic
      level63Forgetful.nonconstant f x

theorem ord_place_pullback (x : CoverCurve) (f : BaseField) :
    (place x).ord (pullback f) = (place (level63Forgetful x)).ord f := by
  by_cases hf : f = 0
  · subst hf
    simp
  have hf' : pullback f ≠ 0 := (map_ne_zero pullback).mpr hf
  have h := order_pullback x f
  rw [← coe_ord_place x hf', ← coe_ord_place _ hf] at h
  exact_mod_cast h

/-- Every place of the base field is the place of the image of a point of the cover. -/
theorem exists_place_eq (P : Place ℂ BaseField) :
    ∃ x : CoverCurve, place (level63Forgetful x) = P := by
  obtain ⟨y, rfl⟩ := place_surjective P
  obtain ⟨x, rfl⟩ := level63Forgetful.surjective y
  exact ⟨x, rfl⟩

/-! ### The pencil parameter descends -/

theorem card_coverFieldAut : Nat.card (CoverField ≃ₐ[ℂ] CoverField) = 96 :=
  (Nat.card_congr (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve))).symm.trans
    card_coverAut_eq_96

/-- Every complex automorphism of the cover field fixes the explicit pencil parameter. -/
theorem coverFieldAut_fixes_parameter (σ : CoverField ≃ₐ[ℂ] CoverField) :
    σ QuotientPencil.parameter = QuotientPencil.parameter := by
  obtain ⟨_, _, hcard⟩ :=
    parameter_quotient_of_packedRemainderBounds QuotientPencil.Tower.packedRemainderBounds
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Nat.finite_of_card_ne_zero (by
    rw [card_coverFieldAut]; decide)
  let r : (CoverField ≃ₐ[pencilField] CoverField) → (CoverField ≃ₐ[ℂ] CoverField) :=
    fun τ ↦ τ.restrictScalars ℂ
  have hr : Function.Injective r := fun a b h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  obtain ⟨τ, rfl⟩ := (hr.bijective_of_nat_card_le (by rw [card_coverFieldAut, hcard])).2 σ
  exact τ.commutes ⟨QuotientPencil.parameter, IntermediateField.mem_adjoin_simple_self ℂ _⟩

instance : CharZero BaseField :=
  charZero_of_injective_algebraMap (algebraMap ℂ BaseField).injective

instance : CharZero CoverField :=
  charZero_of_injective_algebraMap (algebraMap ℂ CoverField).injective

instance : FiniteDimensional BaseField CoverField :=
  Module.finite_of_finrank_pos (by rw [finrank_coverField]; decide)

theorem exists_baseParameter : ∃ t : BaseField, pullback t = QuotientPencil.parameter := by
  have : IsGalois BaseField CoverField := inferInstance
  have hfix : ∀ σ : CoverField ≃ₐ[BaseField] CoverField,
      σ QuotientPencil.parameter = QuotientPencil.parameter :=
    fun σ ↦ coverFieldAut_fixes_parameter (σ.restrictScalars ℂ)
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := BaseField)
    QuotientPencil.parameter).mpr hfix
  exact ⟨y, hy⟩

/-- The degree-six pencil parameter, as a meromorphic function on `X₀(63)`. -/
def baseParameter : BaseField := exists_baseParameter.choose

theorem pullback_baseParameter : pullback baseParameter = QuotientPencil.parameter :=
  exists_baseParameter.choose_spec

theorem baseParameter_transcendental : Transcendental ℂ baseParameter := by
  intro h
  apply QuotientPencil.parameter_transcendental
  rw [← pullback_baseParameter]
  exact h.algHom pullback

/-- The rational field generated by the descended pencil parameter. -/
def basePencilField : IntermediateField ℂ BaseField :=
  IntermediateField.adjoin ℂ {baseParameter}

instance basePencilField_finiteDimensional : FiniteDimensional basePencilField BaseField :=
  MeromorphicFunction.isFunctionField.finiteDimensional_adjoin baseParameter_transcendental

/-- The base pencil field maps onto the pencil field of the cover. -/
theorem map_basePencilField : basePencilField.map pullback = pencilField := by
  rw [basePencilField, IntermediateField.adjoin_map, Set.image_singleton, pullback_baseParameter]
  rfl

private def basePencilEquiv : basePencilField ≃+* pencilField :=
  ((IntermediateField.equivMap basePencilField pullback).trans
    (IntermediateField.equivOfEq map_basePencilField)).toRingEquiv

private instance basePencilCoverAlgebra : Algebra basePencilField CoverField :=
  (pullback.toRingHom.comp (algebraMap basePencilField BaseField)).toAlgebra

private instance : IsScalarTower basePencilField BaseField CoverField :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem finrank_basePencil_cover : Module.finrank basePencilField CoverField = 96 := by
  obtain ⟨h96, _, _⟩ :=
    parameter_quotient_of_packedRemainderBounds QuotientPencil.Tower.packedRemainderBounds
  rw [← h96]
  exact Algebra.finrank_eq_of_equiv_equiv basePencilEquiv (RingEquiv.refl CoverField)
    (RingHom.ext fun _ ↦ rfl)

/-- The pencil of `X₀(63)` has degree 48. -/
theorem finrank_basePencilField : Module.finrank basePencilField BaseField = 48 := by
  have h := Module.finrank_mul_finrank basePencilField BaseField CoverField
  rw [finrank_coverField, finrank_basePencil_cover] at h
  omega

/-- A base automorphism lifting to the cover fixes the descended parameter. -/
theorem comapAlgEquiv_baseParameter_of_lifts (a : BaseAut) (u : CoverAut)
    (hu : ∀ x : CoverCurve, level63Forgetful (u x) = a (level63Forgetful x)) :
    comapAlgEquiv a baseParameter = baseParameter := by
  apply (pullback : BaseField →ₐ[ℂ] CoverField).toRingHom.injective
  change pullback (comapAlgEquiv a baseParameter) = pullback baseParameter
  rw [← (commutes_iff_pullback_commutes a u).mp hu, pullback_baseParameter]
  exact coverFieldAut_fixes_parameter _

theorem comapAlgEquiv_mem_fixingSubgroup (a : BaseAut) (ha : a ∈ descentHom.range) :
    comapAlgEquiv a ∈ basePencilField.fixingSubgroup := by
  obtain ⟨u, rfl⟩ := ha
  have hfix := comapAlgEquiv_baseParameter_of_lifts _ u.val (descentHom_apply u)
  let H := MulAction.stabilizer (BaseField ≃ₐ[ℂ] BaseField) baseParameter
  have hle : basePencilField ≤ IntermediateField.fixedField H := by
    rw [basePencilField, IntermediateField.adjoin_simple_le_iff]
    intro σ
    exact MulAction.mem_stabilizer_iff.mp σ.property
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup H basePencilField).mp hle
    (MulAction.mem_stabilizer_iff.mpr hfix)

theorem le_card_basePencilAut :
    48 ≤ Nat.card (BaseField ≃ₐ[basePencilField] BaseField) := by
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv basePencilField).toEquiv,
    ← card_descentHom_range]
  let f : descentHom.range → basePencilField.fixingSubgroup :=
    fun a ↦ ⟨comapAlgEquiv a.val, comapAlgEquiv_mem_fixingSubgroup a.val a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply (MeromorphicComparison.comapEquiv (X := BaseCurve) (Y := BaseCurve)).injective
    exact congrArg Subtype.val h
  exact Nat.card_le_card_of_injective f hf

/-- The base field is Galois of degree 48 over the pencil field. -/
theorem basePencilField_isGalois : IsGalois basePencilField BaseField := by
  apply IsGalois.of_card_aut_eq_finrank
  apply le_antisymm _ (finrank_basePencilField ▸ le_card_basePencilAut)
  have hle := card_algHom_le_finrank basePencilField BaseField BaseField
  refine le_trans ?_ hle
  exact Nat.card_le_card_of_injective _ (fun a b h ↦ AlgEquiv.coe_toAlgHom_injective h)

end

end Paper60.Level63.Base
