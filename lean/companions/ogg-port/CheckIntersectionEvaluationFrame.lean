import CheckIntersectionEvaluation

/-! # Evaluation frames avoiding branch values

A nonzero differential and its pullback have finite divisor support.
Away from both supports the characteristic-zero local formula forces
ramification index one. Thus the frame can be chosen off every branch
value, even with an additional finite set of points to exclude.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Paper60.OggHecke
open P2MW.S_AlgebraicCurve_Differential_correspondence_mem_regularDifferentials.AlgebraicCurve
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open P2MW.S_AlgebraicCurve_exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice.AlgebraicCurve.AbelJacobiPullbackProof

noncomputable section

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [IsCurveOver K T]

attribute [local instance] IsCurveOver.instNontrivialKaehler IsCurveOver.instFiniteResidue
  IsCurveOver.toHasPrincipalDivisors

variable (hfg : ∃ t : F, Transcendental K t ∧
  FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
  (φ : F →ₐ[K] T) (hφ : φ.toRingHom.IsIntegral) (hfφ : FiniteAlong K φ)

include hfg hfφ in
omit [IsCurveOver K F] in
theorem ord_pullback_dCoord (w : Place K T) :
    let x := Place.restrictAlong φ hφ w
    let d := w.differentialCoeff (Differential.pullbackAlong φ x.dCoord)
    d ≠ 0 ∧ w.ord d = (Place.ramificationIndexAlong φ w : ℤ) - 1 := by
  let x := Place.restrictAlong φ hφ w
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  obtain ⟨t, ht, hfd⟩ := id hfg'
  let : Algebra.EssFiniteType K T := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let : w.DCoordGenerates := dCoordGenerates_of_isCurveOver w
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have hπ : w.ord (φ x.dCoordFn) = (w.ramificationIndex F : ℤ) := by
    change w.ord (algebraMap F T (w.restrict F).dCoordFn) = _
    rw [Place.ord_restrict, Place.ord_dCoordFn, mul_one]
  have hpos : 0 < w.ord (φ x.dCoordFn) := by
    rw [hπ]
    exact_mod_cast w.ramificationIndex_pos
  have hne : φ x.dCoordFn ≠ 0 := by
    intro hz
    rw [hz, Place.ord_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨δ, hδ, ho, hd⟩ := Place.LocalDerivation.exists_D_eq_smul_D_of_ord_pos
    w hfg' w.ord_dCoordFn hne hpos
  have hc : Differential.pullbackAlong φ x.dCoord = δ • w.dCoord := by
    rw [x.dCoord_eq_D_dCoordFn, Differential.pullbackAlong_D, w.dCoord_eq_D_dCoordFn, hd]
  rw [hπ] at ho
  change w.differentialCoeff (Differential.pullbackAlong φ x.dCoord) ≠ 0 ∧
    w.ord (w.differentialCoeff (Differential.pullbackAlong φ x.dCoord)) = _
  rw [w.differentialCoeff_unique hc]
  exact ⟨hδ, ho⟩

include hfg hfφ in
/-- Evaluate a pulled back regular differential by the local derivative
of the morphism and the value on the base curve. -/
theorem value_pullback (w : Place K T) (ω : ↥(regularDifferentials K F)) :
    let x := Place.restrictAlong φ hφ w
    value w (Differential.pullbackAlong φ ω) =
      value x ω * value w (Differential.pullbackAlong φ x.dCoord) := by
  let x := Place.restrictAlong φ hφ w
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  obtain ⟨t, ht, hfd⟩ := id hfg'
  obtain ⟨s, hs, hfs⟩ := id hfg
  let : Algebra.EssFiniteType K T := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hs hfs
  let : ∀ w : Place K T, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have hm : φ (x.differentialCoeff ω) ∈ w.toValuationSubring :=
    (w.mem_restrict_iff (F := F)).mp (differentialCoeff_mem ω.property x)
  obtain ⟨hd, ho⟩ := ord_pullback_dCoord hfg φ hφ hfφ w
  have hpos : 0 < Place.ramificationIndexAlong φ w := w.ramificationIndex_pos (F := F)
  have hc := Place.TraceDifferentBound.mem_of_ord_nonneg' w hd (by rw [ho]; omega)
  dsimp only [value]
  rw [← x.differentialCoeff_smul_dCoord ω.val, Differential.pullbackAlong_smul,
    w.differentialCoeff_smul, w.evalAt_mul_of_mem (isRational w) hm hc,
    ← evalAt_restrictAlong φ hφ w (isRational w) (isRational x),
    x.differentialCoeff_smul_dCoord]

include hfg hfφ hφ in
/-- The branch values of a finite map lie in a finite set. -/
theorem exists_unramified_off :
    ∃ B : Finset (Place K F), ∀ x ∉ B, ∀ w ∈ Place.fiberAlong φ hφ x,
      Place.ramificationIndexAlong φ w = 1 := by
  classical
  by_cases hex : Nonempty (Place K T)
  swap
  · exact ⟨∅, fun _ _ w _ => (hex ⟨w⟩).elim⟩
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  obtain ⟨t, ht, hfd⟩ := hfg'
  obtain ⟨s, hs, hfs⟩ := id hfg
  let : Algebra.EssFiniteType K T := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hs hfs
  let : ∀ w : Place K T, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  have : HasCanonicalDivisor (K := K) (F := T) := hasCanonicalDivisor_of_isCurveOver
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  have hc (w : Place K T) :
      let x := Place.restrictAlong φ hφ w
      let g := w.differentialCoeff (Differential.pullbackAlong φ ω)
      g ≠ 0 ∧ w.ord g = (Place.ramificationIndexAlong φ w : ℤ) * x.ordDifferential ω +
        ((Place.ramificationIndexAlong φ w : ℤ) - 1) := by
    let x := Place.restrictAlong φ hφ w
    let := algebraAlong φ
    have := isScalarTower_along φ
    have := isIntegral_along φ hφ
    have hne : φ (x.differentialCoeff ω) ≠ 0 :=
      (map_ne_zero_iff _ φ.injective).mpr (x.differentialCoeff_ne_zero hω)
    obtain ⟨hd, ho⟩ := ord_pullback_dCoord hfg φ hφ hfφ w
    have he : Differential.pullbackAlong φ ω =
        φ (x.differentialCoeff ω) • Differential.pullbackAlong φ x.dCoord := by
      rw [← Differential.pullbackAlong_smul, x.differentialCoeff_smul_dCoord]
    dsimp only
    rw [he, w.differentialCoeff_smul, w.ord_mul hne hd, ho]
    exact ⟨mul_ne_zero hne hd, congrArg (· + _) (w.ord_restrict (F := F) (x.differentialCoeff ω))⟩
  have hη : Differential.pullbackAlong φ ω ≠ 0 := by
    let w := hex.some
    intro hz
    exact (hc w).1 (w.differentialCoeff_unique (hz.trans (zero_smul _ _).symm))
  refine ⟨(canonicalDivisorOf hω).support ∪
    (canonicalDivisorOf hη).support.image (Place.restrictAlong φ hφ), ?_⟩
  intro x hx w hw
  obtain rfl := (Place.mem_fiberAlong.mp hw).symm
  have hx' := (Finset.notMem_union.mp hx).1
  have hw' : w ∉ (canonicalDivisorOf hη).support :=
    fun h => (Finset.notMem_union.mp hx).2 (Finset.mem_image_of_mem _ h)
  rw [Finsupp.notMem_support_iff, canonicalDivisorOf_apply] at hx' hw'
  have he := (hc w).2
  change w.ordDifferential (Differential.pullbackAlong φ ω) = _ at he
  rw [hx', hw', mul_zero, zero_add] at he
  omega

include hfg hfφ hφ in
theorem exists_frame_unramified [HasCanonicalDivisor (K := K) (F := F)] (s : Finset (Place K F)) :
    ∃ f : Frame K F (genus K F), (∀ i, f.point i ∉ s) ∧
      ∀ i, ∀ w ∈ Place.fiberAlong φ hφ (f.point i), Place.ramificationIndexAlong φ w = 1 := by
  classical
  obtain ⟨B, hB⟩ := exists_unramified_off hfg φ hφ hfφ
  obtain ⟨f, hf⟩ := exists_frame_avoiding hfg (s ∪ B)
  exact ⟨f, fun i => (Finset.notMem_union.mp (hf i)).1,
    fun i => hB _ (Finset.notMem_union.mp (hf i)).2⟩

#print axioms ord_pullback_dCoord
#print axioms value_pullback
#print axioms exists_unramified_off
#print axioms exists_frame_unramified

end
end Paper60.OggPort.Cauchy
