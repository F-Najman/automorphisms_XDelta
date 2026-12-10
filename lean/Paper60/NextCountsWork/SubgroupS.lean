import Paper60.NextCountsWork.Bridge
import Paper60.Exceptional37Work.Model37
import Paper60.Exceptional37Work.BaseModelDegree
import Paper60.Exceptional37Work.BaseOrder
import Paper60.Exceptional37Work.Lift

/-! # The order-six subgroup `S = ⟨D, ι̃⟩` and its fixed field `ℂ(x̃)`

Let `y² = -x⁶ - 9x⁴ - 11x² + 37` be the Mazur–Swinnerton-Dyer model in the function field of
the actual curve `X₀(37)` (`Base37.msd_exists`), and `x̃ = x ∘ π`, `ỹ = y ∘ π` its pullbacks to
`X_Δ₃₇(37)`.  The stabilizer `S` of `x̃` in `Aut(ℂ(X_Δ₃₇(37))/ℂ)` contains the deck group and a
lift of the involution `y ↦ -y`; it has order six and fixed field exactly `ℂ(x̃)`
(`exists_subgroupS`).
-/

namespace Paper60.Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction IntermediateField Polynomial
open scoped IntermediateField
open Paper60.Base37.Upper

local notation "Gal" => CoverField ≃ₐ[ℂ] CoverField

theorem finrank_adjoin_pullback {x : BaseField} (hdeg : Module.finrank ℂ⟮x⟯ BaseField = 2) :
    Module.finrank ℂ⟮pullback x⟯ CoverField = 6 := by
  haveI : FiniteDimensional ℂ⟮x⟯ BaseField := Module.finite_of_finrank_pos (by omega)
  have hmap : ℂ⟮x⟯.map pullback = ℂ⟮pullback x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  let eqv : ℂ⟮x⟯ ≃+* ℂ⟮pullback x⟯ :=
    ((IntermediateField.equivMap ℂ⟮x⟯ pullback).trans
      (IntermediateField.equivOfEq hmap)).toRingEquiv
  letI : Algebra ℂ⟮x⟯ CoverField := (pullback.toRingHom.comp (algebraMap ℂ⟮x⟯ BaseField)).toAlgebra
  haveI : IsScalarTower ℂ⟮x⟯ BaseField CoverField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h1 : Module.finrank ℂ⟮x⟯ CoverField = Module.finrank ℂ⟮pullback x⟯ CoverField :=
    Algebra.finrank_eq_of_equiv_equiv eqv (RingEquiv.refl CoverField) (RingHom.ext fun _ ↦ rfl)
  have h2 := Module.finrank_mul_finrank ℂ⟮x⟯ BaseField CoverField
  rw [hdeg, finrank_coverField, h1] at h2
  omega

/-- **The subgroup `S`.** -/
theorem exists_subgroupS : ∃ (S : Subgroup Gal) (x y : CoverField),
    Nat.card S = 6 ∧ Transcendental ℂ x ∧ fixedField S = ℂ⟮x⟯ ∧
      y ^ 2 = aeval x sexticPoly ∧
      ∀ d : CoverField ≃ₐ[BaseField] CoverField, d.restrictScalars ℂ ∈ S := by
  classical
  obtain ⟨x, y, hxnc, hy0⟩ := Base37.msd_exists
  have hx : Transcendental ℂ (x : BaseField) := Base37.transcendental_of_not_mem_range hxnc
  have hy : (y : BaseField) ^ 2 = aeval (x : BaseField) sexticPoly := by
    have h9 : algebraMap ℂ BaseField 9 = 9 := map_ofNat _ 9
    have h11 : algebraMap ℂ BaseField 11 = 11 := map_ofNat _ 11
    have h37 : algebraMap ℂ BaseField 37 = 37 := map_ofNat _ 37
    rw [hy0]; simp only [sexticPoly, map_add, map_sub, map_neg, map_mul, map_pow, aeval_X,
      aeval_C, h9, h11, h37]
  have hdeg : Module.finrank ℂ⟮(x : BaseField)⟯ BaseField = 2 :=
    finrank_adjoin_eq_two_of_model (MeromorphicFunction.isFunctionField (X := BaseCurve))
      isIntegrallyClosedIn_of_isAlgClosed field_genus hx hy
  haveI : FiniteDimensional ℂ⟮(x : BaseField)⟯ BaseField := Module.finite_of_finrank_pos (by omega)
  -- the involution `σ` of `ℂ(X₀(37)) / ℂ(x)`
  have hcard := IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two ℂ⟮(x : BaseField)⟯ hdeg
  have hfin : Finite (ℂ⟮(x : BaseField)⟯.fixingSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hnt : Nontrivial (ℂ⟮(x : BaseField)⟯.fixingSubgroup) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨⟨σ, hσ⟩, hne⟩ := exists_ne (1 : ℂ⟮(x : BaseField)⟯.fixingSubgroup)
  have hσ' : ∀ z : ℂ⟮(x : BaseField)⟯, σ z = z :=
    fun z => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z z.2
  have hσ1 : σ ≠ 1 := fun h => hne (Subtype.ext h)
  -- its lift `τ`
  obtain ⟨kd⟩ := nonempty_kummer
  obtain ⟨u, hu⟩ := norm_mul_cube (MeromorphicFunction.isFunctionField (X := BaseCurve)) x hx hdeg
    σ hσ1 hσ' kd.h kd.h_ne (cube_ord kd)
  obtain ⟨τ0, hτ0⟩ := kd.exists_lift σ.toRingEquiv u hu
  let τ : Gal := AlgEquiv.ofRingEquiv (f := τ0) fun c => by
    have e : algebraMap ℂ CoverField c = algebraMap BaseField CoverField (algebraMap ℂ BaseField c) :=
      IsScalarTower.algebraMap_apply ℂ BaseField CoverField c
    rw [e, hτ0]
    show algebraMap BaseField CoverField (σ (algebraMap ℂ BaseField c)) = _
    rw [σ.commutes]
  have hτ : ∀ k : BaseField, τ (pullback k) = pullback (σ k) := fun k => hτ0 k
  -- the subgroup
  haveI : Finite Gal := Finite.of_injective _ autField.symm.injective
  set xt := pullback x
  set yt := pullback y
  let S : Subgroup Gal := MulAction.stabilizer Gal xt
  have hmemS : ∀ g : Gal, g ∈ S ↔ g xt = xt := fun g => Iff.rfl
  have hxt : Transcendental ℂ xt := fun h =>
    hx ((isAlgebraic_algHom_iff pullback (RingHom.injective pullback.toRingHom)).mp h)
  have hdeck : ∀ d : CoverField ≃ₐ[BaseField] CoverField, d.restrictScalars ℂ ∈ S := by
    intro d
    rw [hmemS]
    exact d.commutes x
  have hτS : τ ∈ S := by
    rw [hmemS, hτ]
    exact congrArg pullback (hσ' ⟨x, mem_adjoin_simple_self ℂ x⟩)
  -- the fixed field
  have hfix : fixedField S = ℂ⟮xt⟯ := by
    apply le_antisymm
    · intro z hz
      have hzS : ∀ g ∈ S, g z = z := (mem_fixedField_iff S z).mp hz
      haveI := isGalois_cover
      obtain ⟨w, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := BaseField) z).mpr
        fun d => hzS _ (hdeck d)
      have hσw : σ w = w := by
        have h1 := hzS τ hτS
        rw [algebraMap_eq, hτ] at h1
        exact RingHom.injective pullback.toRingHom h1
      -- `w ∈ ℂ(x)`
      set H := ℂ⟮(x : BaseField)⟯.fixingSubgroup
      have hwH : w ∈ fixedField H := by
        rw [mem_fixedField_iff]
        intro h hh
        obtain ⟨y0, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).mp hcard
        by_cases h1 : (⟨h, hh⟩ : H) = 1
        · rw [show h = 1 from congrArg Subtype.val h1]; rfl
        · have e1 := huniq _ h1
          have e2 := huniq ⟨σ, hσ⟩ hne
          have : h = σ := congrArg Subtype.val (e1.trans e2.symm)
          rw [this, hσw]
      have hle : ℂ⟮(x : BaseField)⟯ ≤ fixedField H := fun z hz ↦
        (mem_fixedField_iff H z).mpr fun h hh ↦ (mem_fixingSubgroup_iff _ _).mp hh z hz
      have hfr : Module.finrank ℂ⟮(x : BaseField)⟯ BaseField =
          Module.finrank (fixedField H) BaseField := by
        rw [hdeg, ← IsGaloisGroup.card_eq_finrank H (fixedField H) BaseField, hcard]
      have heq := IntermediateField.eq_of_le_of_finrank_eq' hle hfr
      rw [← heq] at hwH
      have hmap : ℂ⟮(x : BaseField)⟯.map pullback = ℂ⟮xt⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
      rw [← hmap]
      exact ⟨w, hwH, rfl⟩
    · rw [adjoin_simple_le_iff, mem_fixedField_iff]
      intro g hg
      exact hg
  refine ⟨S, xt, yt, ?_, hxt, hfix, ?_, hdeck⟩
  · rw [IsGaloisGroup.card_eq_finrank S (fixedField S) CoverField, hfix]
    exact finrank_adjoin_pullback hdeg
  · rw [← map_pow, hy, aeval_algHom_apply]

end Paper60.Level37

#print axioms Paper60.Level37.finrank_adjoin_pullback
#print axioms Paper60.Level37.exists_subgroupS
