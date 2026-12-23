import CheckNonCMFaithfulness
import CheckAnalyticPicard
import Theorems.Thm_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open TauCeti KaehlerDifferential
open scoped IntermediateField

noncomputable section

variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]

/-- FLT regular differentials are exactly the Kähler differentials in the
image of the valuation ring at every Tau Ceti place. -/
theorem mem_nativeRegularDifferentials_iff_forall_place
    (hF : IsFunctionField k F) {ω : Ω[F⁄k]} :
    ω ∈ AlgebraicCurve.regularDifferentials k F ↔
      ∀ P : TauCeti.Place k F, ω ∈ (KaehlerDifferential.map k k P.integers F).range := by
  constructor
  · intro hω P
    let Q : AlgebraicCurve.Place k F :=
      ⟨P.integers, P.algebraMap_mem_integers, P.integers_ne_top, inferInstance⟩
    obtain ⟨f, hf, he⟩ := AlgebraicCurve.mem_regularDifferentials_iff.mp hω Q
    let a : P.integers := ⟨f, hf⟩
    let t : P.integers := (IsDiscreteValuationRing.exists_irreducible Q.toValuationSubring).choose
    change ω = f • D k F (t : F) at he
    refine ⟨a • D k P.integers t, ?_⟩
    rw [map_smul, map_D, ← algebraMap_smul F]
    exact he.symm
  · intro hω
    apply AlgebraicCurve.mem_regularDifferentials_iff.mpr
    intro Q
    let P := (normalizedNativePlaceEquiv (k := k) (F := F)).symm Q
    have hPQ : normalizedNativePlaceEquiv P = Q := normalizedNativePlaceEquiv.apply_symm_apply Q
    have hRing : P.integers = Q.toValuationSubring :=
      congrArg AlgebraicCurve.Place.toValuationSubring hPQ
    obtain ⟨t, htQ, htD⟩ := Q.exists_ord_eq_one_and_dCoord_eq
    have ht : P.ord t = 1 := by
      rw [← normalizedNativePlaceEquiv_ord P t, hPQ, htQ]
    have htr := P.transcendental_of_ord_ne_zero (show P.ord t ≠ 0 by rw [ht]; decide)
    have : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin htr
    have : Algebra.IsSeparable k⟮t⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : Algebra.IsSeparable k P.ResidueField := P.isSeparable_residueField_of_degree_eq_one
      (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
    let f := (kaehlerBasisOfSeparating htr).coord () ω
    have hf : f ∈ P.integers := (P.mem_range_map_iff_coord_mem_integers ht htr ω).mp (hω P)
    refine ⟨f, hRing ▸ hf, ?_⟩
    rw [htD]
    simpa only [f, Module.Basis.coord_apply, Finset.univ_unique, Finset.sum_singleton,
      kaehlerBasisOfSeparating_apply] using ((kaehlerBasisOfSeparating htr).sum_repr ω).symm

omit [CharZero k] in
private theorem exactConstantField (hF : IsFunctionField k F) : IsIntegrallyClosedIn k F := by
  let : Infinite (TauCeti.Place k F) := TauCeti.Place.infinite hF
  obtain ⟨P⟩ : Nonempty (TauCeti.Place k F) := inferInstance
  exact P.isIntegrallyClosedIn_of_degree_eq_one
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)

/-- The native regular differential space and the zero Weil differential
filtration have the same dimension, via the Kähler–Weil comparison. -/
theorem finrank_nativeRegularDifferentials_eq_tauCeti_genus (hF : IsFunctionField k F) :
    Module.finrank k ↥(AlgebraicCurve.regularDifferentials k F) = TauCeti.genus k F := by
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  let : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht
  let : Algebra.IsSeparable k⟮t⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hex := exactConstantField hF
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex ht
  let C := (weilDifferentialSpace k F).subtype ∘ₗ (e.restrictScalars k).toLinearMap
  have hC : Function.Injective C := Subtype.val_injective.comp e.injective
  let U := AlgebraicCurve.regularDifferentials k F
  let W := weilDifferentialFiltration (0 : TauCeti.Divisor k F)
  have hregular (w : weilDifferentialSpace k F) :
      (w : Module.Dual k (repartitionSpace k F)) ∈ W ↔ e.symm w ∈ U := by
    by_cases hw : (w : Module.Dual k (repartitionSpace k F)) = 0
    · have hzero : w = 0 := Subtype.ext hw
      simp only [hzero, Submodule.coe_zero, map_zero, zero_mem]
    · rw [mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hF hex w.property hw,
        mem_nativeRegularDifferentials_iff_forall_place hF]
      exact forall_congr' fun P => (P.mem_range_map_iff_weilDifferentialOrder_nonneg hF hex ht w hw).symm
  have hImage : U.map C = W := by
    apply le_antisymm
    · rintro _ ⟨ω, hω, rfl⟩
      exact (hregular (e ω)).mpr (by rwa [LinearEquiv.symm_apply_apply])
    · intro w hw
      let w' : weilDifferentialSpace k F := ⟨w, weilDifferentialFiltration_le_weilDifferentialSpace _ hw⟩
      refine ⟨e.symm w', (hregular w').mp hw, ?_⟩
      change (e (e.symm w') : Module.Dual k (repartitionSpace k F)) = w
      rw [LinearEquiv.apply_symm_apply]
  calc
    Module.finrank k U = Module.finrank k ↥(U.map C) := (Submodule.equivMapOfInjective C hC U).finrank_eq
    _ = Module.finrank k W := by rw [hImage]
    _ = TauCeti.genus k F := finrank_weilDifferentialFiltration_zero hF hex

/-- The FLT and Tau Ceti genera agree on a function field over an
algebraically closed characteristic-zero constant field. -/
theorem native_genus_eq_tauCeti_genus (hF : IsFunctionField k F) :
    ∀ [AlgebraicCurve.HasCanonicalDivisor (K := k) (F := F)],
      AlgebraicCurve.genus k F = TauCeti.genus k F := by
  intro hK
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have : Algebra.EssFiniteType k F := hF.essFiniteType
  have : AlgebraicCurve.IsCurveOver k F := AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental x hx
  exact (AlgebraicCurve.finite_and_finrank_regularDifferentials_eq_genus (K := k) (F := F)).2.symm.trans
    (finrank_nativeRegularDifferentials_eq_tauCeti_genus hF)

#print axioms mem_nativeRegularDifferentials_iff_forall_place
#print axioms finrank_nativeRegularDifferentials_eq_tauCeti_genus
#print axioms native_genus_eq_tauCeti_genus

end
end Paper60.OggPort
