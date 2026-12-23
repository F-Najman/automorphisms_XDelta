import CheckReductionTateFrobenius
import Theorems.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.Thm_AlgebraicCurve_finiteDimensional_adjoin_of_transcendental
import Theorems.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap

/-! # The finite-field model of the q-expansion field

The base-change argument is adapted from FLT's
`S_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt`,
at the pinned revision 6e837e753555. We retain the model and the identity on the
chosen prime-field generators for the torsion trace formula. -/

namespace Paper60.Specialization.Count
open ModularCurve AlgebraicCurve Polynomial IntermediateField HahnSeries
open scoped MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

section CoeffMap

variable {K₀ K : Type*} [Field K₀] [Field K] (φ : K₀ →+* K) (Γ : Subgroup SL(2, ℤ))

theorem coeffMap_intSeriesC (q : PowerSeries ℤ) : coeffMap φ (intSeriesC K₀ q) = intSeriesC K q := by
  ext k
  rw [coeffMap_coeff]
  rcases lt_or_ge k 0 with hk | hk
  · rw [intSeriesC, intSeriesC, ofPowerSeries_coeff_of_neg _ hk, ofPowerSeries_coeff_of_neg _ hk, map_zero]
  · lift k to ℕ using hk with k
    rw [intSeriesC, intSeriesC, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast, map_intCast]

theorem coeffMap_injective' : Function.Injective (coeffMap φ) := by
  intro x y h
  ext n
  have := congrArg (fun z : LaurentSeries K => z.coeff n) h
  simp only [coeffMap_coeff] at this
  exact φ.injective this

include φ in
theorem intSeriesC_ne_zero_iff (q : PowerSeries ℤ) : intSeriesC K q ≠ 0 ↔ intSeriesC K₀ q ≠ 0 := by
  rw [← coeffMap_intSeriesC φ]
  refine ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h ?_⟩
  exact coeffMap_injective' φ (h0.trans (map_zero _).symm)

theorem coeffMap_algebraMap' (c : K₀) :
    coeffMap φ (algebraMap K₀ (LaurentSeries K₀) c) = algebraMap K (LaurentSeries K) (φ c) := by
  rw [algebraMap_laurentSeries_eq_single, coeffMap_single, ← algebraMap_laurentSeries_eq_single]

theorem intFormRatiosC_eq_image :
    intFormRatiosC K Γ = coeffMap φ '' intFormRatiosC K₀ Γ := by
  ext y
  constructor
  · rintro ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩
    refine ⟨intSeriesC K₀ pf / intSeriesC K₀ pg,
      ⟨k, f, g, pf, pg, hf, hg, (intSeriesC_ne_zero_iff φ pg).mp hg0, rfl⟩, ?_⟩
    rw [map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]
  · rintro ⟨x, ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩, rfl⟩
    refine ⟨k, f, g, pf, pg, hf, hg, (intSeriesC_ne_zero_iff φ pg).mpr hg0, ?_⟩
    rw [map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]

theorem coeffMap_mem {x : LaurentSeries K₀} (hx : x ∈ qExpFunctionFieldC K₀ Γ) :
    coeffMap φ x ∈ qExpFunctionFieldC K Γ := by
  let T : Subfield (LaurentSeries K₀) := (qExpFunctionFieldC K Γ).toSubfield.comap (coeffMap φ)
  have hgen : intFormRatiosC K₀ Γ ⊆ (T : Set (LaurentSeries K₀)) := by
    intro y hy
    change coeffMap φ y ∈ qExpFunctionFieldC K Γ
    apply intFormRatiosC_subset K Γ
    rw [intFormRatiosC_eq_image φ Γ]
    exact ⟨y, hy, rfl⟩
  have hconst : Set.range (algebraMap K₀ (LaurentSeries K₀)) ⊆ (T : Set (LaurentSeries K₀)) := by
    rintro y ⟨c, rfl⟩
    change coeffMap φ (algebraMap K₀ (LaurentSeries K₀) c) ∈ qExpFunctionFieldC K Γ
    rw [coeffMap_algebraMap']
    exact (qExpFunctionFieldC K Γ).algebraMap_mem _
  have hle : (qExpFunctionFieldC K₀ Γ).toSubfield ≤ T := by
    rw [qExpFunctionFieldC, IntermediateField.adjoin_toSubfield]
    exact Subfield.closure_le.mpr (Set.union_subset hconst hgen)
  exact hle hx

def baseChange : qExpFunctionFieldC K₀ Γ →+* qExpFunctionFieldC K Γ where
  toFun y := ⟨coeffMap φ y, coeffMap_mem φ Γ y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[scoped simp] theorem coe_baseChange (y : qExpFunctionFieldC K₀ Γ) :
    ((baseChange φ Γ y : qExpFunctionFieldC K Γ) : LaurentSeries K) = coeffMap φ y := rfl

theorem adjoin_preimage_eq_top {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Set L) :
    IntermediateField.adjoin k
        (((↑) : IntermediateField.adjoin k S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  intro x hx
  exact ⟨⟨x, IntermediateField.subset_adjoin k S hx⟩, rfl⟩

theorem adjoin_range_baseChange_eq_top :
    IntermediateField.adjoin K (Set.range (baseChange φ Γ)) = ⊤ := by
  refine top_le_iff.mp ((adjoin_preimage_eq_top (k := K) (intFormRatiosC K Γ)).ge.trans
    (IntermediateField.adjoin.mono _ _ _ ?_))
  rintro x (hx : (x : LaurentSeries K) ∈ intFormRatiosC K Γ)
  obtain ⟨y, hy, hxy⟩ := (Set.ext_iff.mp (intFormRatiosC_eq_image φ Γ) _).mp hx
  exact ⟨⟨y, intFormRatiosC_subset K₀ Γ hy⟩, Subtype.ext (by rw [coe_baseChange, hxy])⟩

theorem exists_transcendental_generator
    (hF : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x) :
    ∃ x₀ : qExpFunctionFieldC K₀ Γ, Transcendental K₀ (x₀ : LaurentSeries K₀) ∧
      Transcendental K (baseChange φ Γ x₀) := by
  obtain ⟨x, hx⟩ := hF

  have h : ∃ y ∈ intFormRatiosC K Γ, Transcendental K y := by
    by_contra hcon
    have halg : Algebra.IsAlgebraic K (qExpFunctionFieldC K Γ) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := K) (E := LaurentSeries K)
        (S := intFormRatiosC K Γ)).mpr fun y hy => by
        by_contra hy'
        exact hcon ⟨y, hy, hy'⟩
    exact hx (halg.isAlgebraic x)
  obtain ⟨y, hy, hyt⟩ := h
  rw [intFormRatiosC_eq_image φ Γ] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  refine ⟨⟨y₀, intFormRatiosC_subset K₀ Γ hy₀⟩, ?_, ?_⟩
  ·
    rintro ⟨f, hf0, hf⟩
    apply hyt
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hf0, ?_⟩
    have key := congrArg (coeffMap φ) hf
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at key
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (coeffMap φ).comp (algebraMap K₀ (LaurentSeries K₀)) =
        (algebraMap K (LaurentSeries K)).comp φ := RingHom.ext fun c => coeffMap_algebraMap' φ c
    rw [← hcomp]
    exact key
  ·
    intro halg
    apply hyt
    have := IntermediateField.isAlgebraic_iff.mp halg
    rwa [coe_baseChange] at this

end CoeffMap

section PrimeField

variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ)) (p : ℕ) [Fact p.Prime] [CharP K p]

abbrev cst : ZMod p →+* K := ZMod.castHom (dvd_refl p) K

theorem frobenius_baseChange (x : qExpFunctionFieldC (ZMod p) Γ) :
    qExpFrobeniusModL K Γ p (baseChange (cst K p) Γ x) = baseChange (cst K p) Γ (x ^ p) := by
  apply Subtype.ext
  rw [coe_qExpFrobeniusModL, coe_baseChange, coe_baseChange, ← ModularCurve.coeffMap_qExpand]
  congr 1
  rw [qExpand_eq_pow_of_coeff_fixed (ZMod p) p (x : LaurentSeries (ZMod p)) (fun k => ZMod.pow_card _)]
  exact (SubmonoidClass.coe_pow x p).symm

end PrimeField

theorem exists_finset_adjoin_eq_top {k E : Type*} [Field k] [Field E] [Algebra k E] (t : E)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set E)) E] :
    ∃ s : Finset E, IntermediateField.adjoin k (s : Set E) = ⊤ := by
  have : Algebra.EssFiniteType k (IntermediateField.adjoin k ({t} : Set E)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨{t}, by rw [Finset.coe_singleton]⟩
  have : Algebra.EssFiniteType k E :=
    Algebra.EssFiniteType.comp k (IntermediateField.adjoin k ({t} : Set E)) E
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k E
  exact ⟨s, hs⟩


abbrev FF (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ)) : Type _ := qExpFunctionFieldC K Γ

theorem finite_model (K : Type*) [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (Γ : Subgroup SL(2, ℤ))
    (hF : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
        (qExpFunctionFieldC K Γ)) :
    letI : Algebra (FF (ZMod p) Γ) (FF K Γ) := (baseChange (cst K p) Γ).toAlgebra
    IsCurveOver (ZMod p) (FF (ZMod p) Γ) ∧
      (∃ s : Finset (FF (ZMod p) Γ), IntermediateField.adjoin (ZMod p) (s : Set (FF (ZMod p) Γ)) = ⊤) ∧
      IntermediateField.adjoin K (Set.range (algebraMap (FF (ZMod p) Γ) (FF K Γ))) = ⊤ ∧
      ∀ y : FF (ZMod p) Γ, qExpFrobeniusModL K Γ p (algebraMap (FF (ZMod p) Γ) (FF K Γ) y) =
        algebraMap (FF (ZMod p) Γ) (FF K Γ) (y ^ Nat.card (ZMod p)) := by
  classical
  obtain ⟨x, hxtr, hxfd⟩ := id hF
  have := hxfd
  have : IsCurveOver K (FF K Γ) := AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hxtr hxfd

  let : Algebra (FF (ZMod p) Γ) (FF K Γ) := (baseChange (cst K p) Γ).toAlgebra
  have hq : Nat.card (ZMod p) = p := Nat.card_zmod p

  obtain ⟨x₀, hx₀, hx₀K⟩ := exists_transcendental_generator (cst K p) Γ ⟨x, hxtr⟩
  have : FiniteDimensional (IntermediateField.adjoin K ({baseChange (cst K p) Γ x₀} : Set (FF K Γ)))
      (FF K Γ) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental x hx₀K
  have hfd₀ : FiniteDimensional (IntermediateField.adjoin (ZMod p) ({x₀} : Set (FF (ZMod p) Γ)))
      (FF (ZMod p) Γ) :=
    (ModularCurve.finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap (cst K p) Γ x₀
      (baseChange (cst K p) Γ x₀) hx₀ rfl).1
  have hx₀' : Transcendental (ZMod p) x₀ := fun h => hx₀ (IntermediateField.isAlgebraic_iff.mp h)
  have : IsCurveOver (ZMod p) (FF (ZMod p) Γ) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hx₀' hfd₀
  have hfg : ∃ s : Finset (FF (ZMod p) Γ),
      IntermediateField.adjoin (ZMod p) (s : Set (FF (ZMod p) Γ)) = ⊤ :=
    haveI := hfd₀
    exists_finset_adjoin_eq_top (k := ZMod p) x₀

  have hgen : IntermediateField.adjoin K (Set.range (algebraMap (FF (ZMod p) Γ) (FF K Γ))) = ⊤ :=
    adjoin_range_baseChange_eq_top (cst K p) Γ
  have hφ : ∀ y : FF (ZMod p) Γ, qExpFrobeniusModL K Γ p (algebraMap (FF (ZMod p) Γ) (FF K Γ) y) =
      algebraMap (FF (ZMod p) Γ) (FF K Γ) (y ^ Nat.card (ZMod p)) := by
    intro y
    rw [hq]
    exact frobenius_baseChange K Γ p y
  exact ⟨inferInstance, hfg, hgen, hφ⟩

end
end Paper60.Specialization.Count
#print axioms Paper60.Specialization.Count.finite_model
