import CheckAnalyticPicard
import CheckPicardCoefficientExtension
import CheckFourierForgetCommutes

/-! # Arithmetic cusp classes on the Fourier field of an intermediate curve

A pole of the rational modular invariant descends through the chosen
coefficient embedding. We transport differences of points as divisors,
then use injectivity on Picard groups to preserve their exact order.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.OggHecke
open TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open Subgroup Subgroup.CompactifiedQuotient
open scoped Manifold MatrixGroups OnePoint UpperHalfPlane
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fc" => laurentBaseChange ℂ F
local notation "gen" => intermediateFourierFieldGenerators N Δ

variable (ι : Qb →ₐ[ℚ] ℂ)

local instance curveCompact : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Rational modular invariant on the arithmetic Fourier field. -/
def arithmeticJ : Fa := by
  have hj : jqModC ℚ ∈ F :=
    IntermediateField.subset_adjoin ℚ _ (jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH N Δ))
  exact ⟨coeffEmb Qb (jqModC ℚ), coeffEmb_mem_laurentBaseChange Qb hj⟩

theorem arithmeticJ_complex :
    complexFourierEmbedding ι F (arithmeticJ N Δ) =
      analyticFourierEquiv N Δ (analyticJ N Δ) := by
  apply Subtype.ext
  change coeffMap ι.toRingHom (coeffMap (algebraMap ℚ Qb) (jqModC ℚ)) =
    analyticQExpansion N Δ (analyticJ N Δ)
  rw [coeffMap_jqModC, coeffMap_jqModC, analyticQExpansion_j]

theorem cusp_pole (c : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit) :
    analyticFourierEquiv N Δ (analyticJ N Δ) ∉
      (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (ofCusp c)).toValuationSubring := by
  change _ ∉ (TauCeti.Place.map (analyticFourierEquiv N Δ)
    (MeromorphicFunction.place (ofCusp c))).integers
  rw [TauCeti.Place.mem_integers_map_iff, AlgEquiv.symm_apply_apply,
    MeromorphicFunction.mem_integers_place_iff, not_not]
  rw [analyticJ, compactifiedQuotientComap_apply, compactifiedQuotientMap_ofCusp,
    TauCeti.ModularGroup.coe_jMeromorphicFunction, TauCeti.ModularGroup.jSphere_ofCusp]

open private exists_complexFourierPlaceLift_of_notMem complexFourierPlaceLift_injective
  complexFourierDivisorConorm_single from CheckPicardCoefficientExtension

theorem cusp_place_exists (c : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit) :
    ∃! v : Place Qb Fa, complexFourierPlaceLift ι F gen v =
      analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (ofCusp c) := by
  obtain ⟨v,hv⟩ := exists_complexFourierPlaceLift_of_notMem ι F gen
    (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (ofCusp c))
    ⟨arithmeticJ N Δ, by rw [arithmeticJ_complex]; exact cusp_pole N Δ c⟩
  exact ⟨v, hv.symm, fun w hw => complexFourierPlaceLift_injective ι F gen (hw.trans hv)⟩

/-- Geometric points over the algebraic closure, realized as complex points
using the prescribed embedding of the constants. -/
def arithmeticPoint (v : Place Qb Fa) : X :=
  (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)).symm
    (complexFourierPlaceLift ι F gen v)

theorem arithmeticPoint_injective : Function.Injective (arithmeticPoint N Δ ι) :=
  (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)).symm.injective.comp
    (complexFourierPlaceLift_injective ι F gen)

theorem arithmeticPoint_spec (v : Place Qb Fa) :
    analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (arithmeticPoint N Δ ι v) =
      complexFourierPlaceLift ι F gen v :=
  Equiv.apply_symm_apply _ _

/-- An arithmetic place for each analytic cusp, with no rationality assumption. -/
def cuspPlace (c : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit) : Place Qb Fa :=
  (cusp_place_exists N Δ ι c).exists.choose

theorem arithmeticPoint_cuspPlace (c : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit) :
    arithmeticPoint N Δ ι (cuspPlace N Δ ι c) = ofCusp c := by
  apply (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)).injective
  rw [arithmeticPoint_spec]
  exact (cusp_place_exists N Δ ι c).exists.choose_spec

theorem arithmeticPoint_iff (v : Place Qb Fa) (x : X) :
    arithmeticPoint N Δ ι v = x ↔
      ∀ f : Fa, f ∈ v.toValuationSubring ↔ fourierMeromorphic N Δ ι f x ≠ ∞ := by
  let P := analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) x
  have he (f : Fa) : f ∈ P.toValuationSubring.comap (complexFourierEmbedding ι F) ↔
      fourierMeromorphic N Δ ι f x ≠ ∞ := by
    change complexFourierEmbedding ι F f ∈
      (TauCeti.Place.map (analyticFourierEquiv N Δ) (MeromorphicFunction.place x)).integers ↔ _
    rw [TauCeti.Place.mem_integers_map_iff, MeromorphicFunction.mem_integers_place_iff]
    rfl
  constructor
  · intro hx f
    rw [← he]
    have hP : P = complexFourierPlaceLift ι F gen v := by
      unfold P
      rw [← hx, arithmeticPoint_spec]
    rw [hP, complexFourierPlaceLift_comap]
  · intro h
    apply (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)).injective
    rw [arithmeticPoint_spec]
    symm
    apply eq_complexFourierPlaceLift
    ext f
    exact (he f).trans (h f).symm

/-- Restriction of arithmetic places under a forgetful map is equivalent to
the analytic fibre condition. This includes the cusps. -/
theorem arithmeticPoint_forget_iff {Δ' : Subgroup (ZMod N)ˣ} (h : Δ ≤ Δ')
    (π : FiniteHolomorphicMap X (Analytic.Curve (gammaDelta N Δ')))
    (hπ : ∀ z : ℍ, π (ofQuotient (Quotient.mk'' z)) = ofQuotient (Quotient.mk'' z))
    (v : Place Qb Fa) (w : Place Qb (xHFunctionFieldBar N Δ')) :
    v.toValuationSubring.comap (fourierForget N h).toRingHom = w.toValuationSubring ↔
      π (arithmeticPoint N Δ ι v) = arithmeticPoint N Δ' ι w := by
  have he (f : xHFunctionFieldBar N Δ') :
      f ∈ v.toValuationSubring.comap (fourierForget N h).toRingHom ↔
        fourierMeromorphic N Δ' ι f (π (arithmeticPoint N Δ ι v)) ≠ ∞ := by
    change fourierForget N h f ∈ v.toValuationSubring ↔ _
    rw [(arithmeticPoint_iff N Δ ι v _).mp rfl, fourierMeromorphic_forget N ι h π hπ,
      MeromorphicFunction.comapₐ_apply, MeromorphicFunction.comap_apply]
  rw [eq_comm (a := π _), arithmeticPoint_iff]
  constructor
  · intro e f
    rw [← e]
    exact he f
  · intro e
    ext f
    exact (he f).trans (e f).symm

/-- The arithmetic degree-zero divisor of the indicated pair of places. -/
def arithmeticDifference (v w : Place Qb Fa) : Divisor.degZero (K := Qb) («F» := Fa) := by
  refine ⟨Finsupp.single v 1 - Finsupp.single w 1, Divisor.mem_degZero.mpr ?_⟩
  obtain ⟨x,hx,hfin⟩ := (gen).1
  let : IsCurveOver Qb Fa := isCurveOver_of_isAlgClosed_of_transcendental x hx
  rw [map_sub, Divisor.degree_single, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, sub_self]

/-- Geometric cusps can be detected without choosing a complex embedding. -/
def IsArithmeticCusp (v : Place Qb Fa) : Prop :=
  arithmeticJ N Δ ∉ v.toValuationSubring

theorem isArithmeticCusp_iff (v : Place Qb Fa) :
    IsArithmeticCusp N Δ v ↔ ∃ c, arithmeticPoint N Δ ι v = ofCusp c := by
  have he : fourierMeromorphic N Δ ι (arithmeticJ N Δ) = analyticJ N Δ := by
    change (analyticFourierEquiv N Δ).symm (complexFourierEmbedding ι F (arithmeticJ N Δ)) = _
    rw [arithmeticJ_complex, AlgEquiv.symm_apply_apply]
  unfold IsArithmeticCusp
  rw [(arithmeticPoint_iff N Δ ι v _).mp rfl, he, not_not, analyticJ,
    compactifiedQuotientComap_apply, TauCeti.ModularGroup.coe_jMeromorphicFunction,
    TauCeti.ModularGroup.jSphere_eq_infty_iff]
  cases arithmeticPoint N Δ ι v with
  | ofQuotient p => simp [compactifiedQuotientMap_ofQuotient]
  | ofCusp c =>
    rw [compactifiedQuotientMap_ofCusp]
    exact iff_of_true (congrArg ofCusp (Subsingleton.elim _ _)) ⟨c,rfl⟩

/-- All arithmetic poles of j correspond bijectively to the analytic cusp orbits. -/
def arithmeticCuspEquiv : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit ≃
    {v : Place Qb Fa // IsArithmeticCusp N Δ v} :=
  Equiv.ofBijective (fun c => ⟨cuspPlace N Δ ι c,
    (isArithmeticCusp_iff N Δ ι _).mpr ⟨c, arithmeticPoint_cuspPlace N Δ ι c⟩⟩) (by
      constructor
      · intro c d h
        have h' := congrArg (fun v => arithmeticPoint N Δ ι v.val) h
        apply ofCusp.inj
        simpa only [arithmeticPoint_cuspPlace] using h'
      · rintro ⟨v,hv⟩
        obtain ⟨c,hc⟩ := (isArithmeticCusp_iff N Δ ι v).mp hv
        exact ⟨c, Subtype.ext (arithmeticPoint_injective N Δ ι
          ((arithmeticPoint_cuspPlace N Δ ι c).trans hc.symm))⟩)

open WeilDivisor

/-- The order on the arithmetic Fourier Jacobian is computed by the same
two-point divisor on the compact Riemann surface. -/
theorem arithmeticDifference_order (v w : Place Qb Fa) :
    addOrderOf (Pic0.mk (arithmeticDifference N Δ v w)) =
      addOrderOf ((MeromorphicFunction.orderSystem X).divisorClass
        (ofPoint (arithmeticPoint N Δ ι v) - ofPoint (arithmeticPoint N Δ ι w))) := by
  let x := arithmeticPoint N Δ ι v
  let y := arithmeticPoint N Δ ι w
  let D := ofPoint x - ofPoint y
  have hd : WeilDivisor.degree D = 0 := by simp [D]
  let e := analyticFourierEquiv N Δ
  have he : complexFourierPicardConorm ι F gen (Pic0.mk (arithmeticDifference N Δ v w)) =
      analyticToNativePic0Equiv e x (analyticPicZeroMk D hd) := by
    rw [complexFourierPicardConorm_mk, analyticToNativePic0Equiv_mk]
    congr 1
    apply Subtype.ext
    change complexFourierDivisorConorm ι F gen (Finsupp.single v 1 - Finsupp.single w 1) =
      WeilDivisor.pushforward (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ))
        (ofPoint (arithmeticPoint N Δ ι v) - ofPoint (arithmeticPoint N Δ ι w))
    rw [map_sub, complexFourierDivisorConorm_single, complexFourierDivisorConorm_single,
      map_sub, pushforward_ofPoint, pushforward_ofPoint, arithmeticPoint_spec, arithmeticPoint_spec]
    rfl
  rw [← addOrderOf_injective _ (complexFourierPicardConorm_injective ι F gen), he,
    AddEquiv.addOrderOf_eq, ← AddSubgroup.addOrderOf_coe]
  rfl

#print axioms cusp_place_exists
#print axioms arithmeticPoint_cuspPlace
#print axioms arithmeticPoint_forget_iff
#print axioms arithmeticCuspEquiv
#print axioms arithmeticDifference_order

end
end Paper60.OggPort
