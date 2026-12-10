import CheckAnalyticHecke
import CheckAnalyticFieldComparison
import CheckComplexHeckeInputs
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import Definitions.Def_AlgebraicCurve_RatFuncPlaces
import TauCeti.FieldTheory.FunctionField.Place.Map

/-! Compact analytic and native Picard comparison for the good-prime Hecke action. -/

namespace Paper60.OggPort

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface Paper60.GonalityBridge
open scoped Manifold

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "S" => MeromorphicFunction.orderSystem X

/-- The degree-zero divisor class of an analytic divisor. -/
def analyticPicZeroMk (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) : AnalyticPicZero X :=
  ⟨(S).divisorClass D, ((S).divisorClass_mem_picZero (fun _ => 1)
    MeromorphicFunction.orderSystem_isUnweightedDegreeZero).mpr (by simpa using hD)⟩

/-- Every compact analytic degree-zero divisor class can be represented away from
a given finite set of points. -/
theorem analyticPicZero_exists_disjoint (C : AnalyticPicZero X) (s : Finset X) :
    ∃ (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0),
      Disjoint D.support s ∧ analyticPicZeroMk D hD = C := by
  classical
  let e := MeromorphicFunction.placeEquiv (X := X)
  obtain ⟨E, hE⟩ := (S).divisorClass_surjective C.val
  obtain ⟨g, hg0, hg⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq (s.image e)
    (fun P => -E.coeff (e.symm P))
  let u := Additive.ofMul (Units.mk0 g hg0)
  let D := E + (S).principalDivisor u
  have hC : (S).divisorClass D = C.val := by
    rw [map_add, (S).divisorClass_principalDivisor, add_zero, hE]
  have hD : WeilDivisor.degree D = 0 := by
    simpa using ((S).divisorClass_mem_picZero (fun _ => 1)
      MeromorphicFunction.orderSystem_isUnweightedDegreeZero).mp (hC ▸ C.property)
  refine ⟨D, hD, Finset.disjoint_left.mpr ?_, Subtype.ext hC⟩
  intro x hx hxs
  apply (WeilDivisor.mem_support_iff.mp hx)
  have h := hg (e x) (Finset.mem_image_of_mem e hxs)
  rw [e.symm_apply_apply] at h
  have hcoeff : ((S).principalDivisor u).coeff x = (MeromorphicFunction.place x).ord g := by
    apply WithTop.coe_injective
    exact (MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x).trans
      (MeromorphicFunction.coe_ord_place x hg0).symm
  rw [show D = E + (S).principalDivisor u by rfl, WeilDivisor.coeff_add, hcoeff]
  change (MeromorphicFunction.place x).ord g = -E.coeff x at h
  rw [h, add_neg_cancel]

/-- Two maps out of analytic Picard agree if they agree on degree-zero divisors
whose supports avoid a prescribed finite set. -/
theorem analyticPicZero_hom_ext_off_finite {B : Type*} [AddCommGroup B]
    (s : Finset X) {f g : AnalyticPicZero X →+ B}
    (h : ∀ (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0), Disjoint D.support s →
      f (analyticPicZeroMk D hD) = g (analyticPicZeroMk D hD)) : f = g := by
  ext C
  obtain ⟨D, hD, hs, rfl⟩ := analyticPicZero_exists_disjoint C s
  exact h D hD hs

section PlaceComparison

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def nativePlace (P : TauCeti.Place k F) : AlgebraicCurve.Place k F where
  toValuationSubring := P.integers
  algebraMap_mem' := fun c => (P.mem_integers_iff).mpr (by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact le_of_eq (P.isTrivialOn.eq_one c hc))
  ne_top' := P.integers_ne_top
  isPrincipalIdealRing' := inferInstance

private def normalizedPlace (Q : AlgebraicCurve.Place k F) : TauCeti.Place k F where
  valuation := Q.adicValuation
  valuation_surjective := Q.heightOneSpectrum.valuation_surjective F
  isTrivialOn := inferInstance

/-- The two place definitions present the same normalized place of a field. -/
def normalizedNativePlaceEquiv : TauCeti.Place k F ≃ AlgebraicCurve.Place k F where
  toFun := nativePlace
  invFun := normalizedPlace
  left_inv P := TauCeti.Place.integers_injective (by
    rw [TauCeti.Place.integers_def]
    exact (nativePlace P).adicValuation_valuationSubring)
  right_inv Q := AlgebraicCurve.Place.ext (by
    show (normalizedPlace Q).integers = Q.toValuationSubring
    rw [TauCeti.Place.integers_def]
    exact Q.adicValuation_valuationSubring)

theorem normalizedNativePlaceEquiv_ord (P : TauCeti.Place k F) (z : F) :
    (normalizedNativePlaceEquiv P).ord z = P.ord z := by
  have h := congrArg TauCeti.Place.valuation (normalizedNativePlaceEquiv.symm_apply_apply P)
  rw [TauCeti.Place.ord_def, AlgebraicCurve.Place.ord]
  change ((nativePlace P).adicValuation : Valuation F _) = P.valuation at h
  change -WithZero.log ((nativePlace P).adicValuation z) = -WithZero.log (P.valuation z)
  rw [h]

/-- An algebra isomorphism from the analytic meromorphic field identifies *all*
compact analytic points with the corresponding native places. -/
def analyticToNativePlaceEquiv {F : Type*} [Field F] [Algebra ℂ F]
    (e : MeromorphicFunction X ≃ₐ[ℂ] F) : X ≃ AlgebraicCurve.Place ℂ F :=
  (MeromorphicFunction.placeEquiv.trans (TauCeti.Place.mapEquiv e)).trans normalizedNativePlaceEquiv

theorem analyticToNativePlaceEquiv_ord {F : Type*} [Field F] [Algebra ℂ F]
    (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x : X) (g : MeromorphicFunction X) :
    (analyticToNativePlaceEquiv e x).ord (e g) = (MeromorphicFunction.place x).ord g := by
  rw [analyticToNativePlaceEquiv, Equiv.trans_apply, normalizedNativePlaceEquiv_ord,
    Equiv.trans_apply, TauCeti.Place.mapEquiv_apply, TauCeti.Place.ord_map_apply]
  rfl

end PlaceComparison

section PicardComparison

variable {F : Type*} [Field F] [Algebra ℂ F]

private theorem nativePlace_degree (P : TauCeti.Place ℂ F) :
    (normalizedNativePlaceEquiv P).deg = P.degree := by
  rfl

theorem analyticToNativePlaceEquiv_degree (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x : X) :
    (analyticToNativePlaceEquiv e x).deg = 1 := by
  rw [analyticToNativePlaceEquiv, Equiv.trans_apply, nativePlace_degree, Equiv.trans_apply,
    TauCeti.Place.mapEquiv_apply, TauCeti.Place.degree_map]
  exact MeromorphicFunction.degree_place x

private theorem analyticToNativeDivisor_degree (e : MeromorphicFunction X ≃ₐ[ℂ] F)
    (D : WeilDivisor X) :
    AlgebraicCurve.Divisor.degree (WeilDivisor.pushforward (analyticToNativePlaceEquiv e) D) =
      WeilDivisor.degree D := by
  induction D using WeilDivisor.induction_add_ofPoint with
  | zero => simp
  | add_ofPoint D x =>
    have hx : AlgebraicCurve.Divisor.degree (WeilDivisor.ofPoint (analyticToNativePlaceEquiv e x)) = 1 := by
      change AlgebraicCurve.Divisor.degree (Finsupp.single (analyticToNativePlaceEquiv e x) 1) = _
      rw [AlgebraicCurve.Divisor.degree_single, analyticToNativePlaceEquiv_degree e x]
      simp
    rw [map_add, map_add, map_add, WeilDivisor.pushforward_ofPoint,
      WeilDivisor.degree_ofPoint, hx, add_left_inj]

private theorem nativePrincipal_iff (e : MeromorphicFunction X ≃ₐ[ℂ] F) (D : WeilDivisor X) :
    AlgebraicCurve.Divisor.IsPrincipal (WeilDivisor.pushforward (analyticToNativePlaceEquiv e) D) ↔
      D ∈ (S).principalSubgroup := by
  let f := analyticToNativePlaceEquiv e
  have hc (x) : (WeilDivisor.pushforward f D) (f x) = D x := by
    exact congrArg (fun E : WeilDivisor X => E x) (WeilDivisor.pullback_pushforward f.injective D)
  have horder (u : Additive (MeromorphicFunction X)ˣ) (x : X) :
      ((S).principalDivisor u) x = (MeromorphicFunction.place x).ord u.toMul := by
    apply WithTop.coe_injective
    exact (MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x).trans
      (MeromorphicFunction.coe_ord_place x (Units.ne_zero _)).symm
  constructor
  · rintro ⟨g, hg, hD⟩
    let u := Additive.ofMul (Units.mk0 (e.symm g) (map_ne_zero e.symm |>.mpr hg))
    refine (S).mem_principalSubgroup.mpr ⟨u, ?_⟩
    apply Finsupp.ext
    intro x
    rw [horder, ← hc x, hD, ← analyticToNativePlaceEquiv_ord e x]
    congr
    exact e.apply_symm_apply g
  · intro h
    obtain ⟨u, rfl⟩ := (S).mem_principalSubgroup.mp h
    refine ⟨e u.toMul, map_ne_zero e |>.mpr (Units.ne_zero _), ?_⟩
    intro W
    obtain ⟨x, rfl⟩ := f.surjective W
    rw [hc, horder, analyticToNativePlaceEquiv_ord e x]

private def nativeDegreeZeroDivisor (e : MeromorphicFunction X ≃ₐ[ℂ] F)
    (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    AlgebraicCurve.Divisor.degZero (K := ℂ) (F := F) :=
  ⟨WeilDivisor.pushforward (analyticToNativePlaceEquiv e) D,
    AlgebraicCurve.Divisor.mem_degZero.mpr ((analyticToNativeDivisor_degree e D).trans hD)⟩

private def nativeClassMap (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x₀ : X) :
    WeilDivisor X →+ AlgebraicCurve.Pic0 ℂ F where
  toFun D := AlgebraicCurve.Pic0.mk (nativeDegreeZeroDivisor e
    (D - WeilDivisor.degree D • WeilDivisor.ofPoint x₀) (by simp))
  map_zero' := by
    rw [← AlgebraicCurve.Pic0.mk_zero]
    congr 1
    apply Subtype.ext
    change WeilDivisor.pushforward _ _ = (0 : AlgebraicCurve.Divisor ℂ F)
    simp
  map_add' D E := by
    rw [← AlgebraicCurve.Pic0.mk_add]
    congr 1
    apply Subtype.ext
    change WeilDivisor.pushforward _ _ = WeilDivisor.pushforward _ _ + WeilDivisor.pushforward _ _
    rw [← map_add]
    congr 1
    rw [map_add, add_zsmul]
    abel

private theorem nativeClassMap_apply_zeroDegree (e : MeromorphicFunction X ≃ₐ[ℂ] F)
    (x₀ : X) (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    nativeClassMap e x₀ D = AlgebraicCurve.Pic0.mk (nativeDegreeZeroDivisor e D hD) := by
  change AlgebraicCurve.Pic0.mk (nativeDegreeZeroDivisor e
    (D - WeilDivisor.degree D • WeilDivisor.ofPoint x₀) _) =
      AlgebraicCurve.Pic0.mk (nativeDegreeZeroDivisor e D hD)
  congr 1
  apply Subtype.ext
  change WeilDivisor.pushforward _ _ = WeilDivisor.pushforward _ _
  rw [hD, zero_zsmul, sub_zero]

/-- The homomorphism on compact Picard classes induced by the meromorphic-field isomorphism. -/
def analyticToNativePic0 (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x₀ : X) :
    AnalyticPicZero X →+ AlgebraicCurve.Pic0 ℂ F :=
  (WeilDivisor.OrderSystem.ClassGroup.lift (S) (H := AlgebraicCurve.Pic0 ℂ F) (nativeClassMap e x₀) (fun u => by
    rw [nativeClassMap_apply_zeroDegree e x₀ _ (by
      have h := MeromorphicFunction.orderSystem_isUnweightedDegreeZero (X := X) u
      simp at h ⊢)]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (nativePrincipal_iff e _).mpr ((S).principalDivisor_mem_principalSubgroup u))).comp
      (AnalyticPicZero X).subtype

theorem analyticToNativePic0_mk (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x₀ : X)
    (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticToNativePic0 e x₀ (analyticPicZeroMk D hD) =
      AlgebraicCurve.Pic0.mk (nativeDegreeZeroDivisor e D hD) := by
  unfold analyticToNativePic0
  rw [AddMonoidHom.comp_apply]
  change WeilDivisor.OrderSystem.ClassGroup.lift (S) _ _ ((S).divisorClass D) = _
  rw [WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass, nativeClassMap_apply_zeroDegree]

private theorem analyticToNativePic0_bijective (e : MeromorphicFunction X ≃ₐ[ℂ] F)
    (x₀ : X) : Function.Bijective (analyticToNativePic0 e x₀) := by
  let f := analyticToNativePlaceEquiv e
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro C hC
    obtain ⟨D, hD, _, rfl⟩ := analyticPicZero_exists_disjoint C ∅
    rw [analyticToNativePic0_mk] at hC
    have h := (QuotientAddGroup.eq_zero_iff (nativeDegreeZeroDivisor e D hD)).mp hC
    exact Subtype.ext ((S).divisorClass_eq_zero_iff.mpr ((nativePrincipal_iff e D).mp h))
  · intro C
    obtain ⟨D, rfl⟩ := AlgebraicCurve.Pic0.mk_surjective C
    let E := WeilDivisor.pushforward f.symm D.val
    have hE : WeilDivisor.pushforward f E = D.val := by
      change ((WeilDivisor.pushforward f).comp (WeilDivisor.pushforward f.symm)) D.val = D.val
      rw [← WeilDivisor.pushforward_comp, f.self_comp_symm, WeilDivisor.pushforward_id]
      rfl
    have hdeg : WeilDivisor.degree E = 0 := by
      rw [← analyticToNativeDivisor_degree e, hE]
      exact AlgebraicCurve.Divisor.mem_degZero.mp D.property
    refine ⟨analyticPicZeroMk E hdeg, ?_⟩
    rw [analyticToNativePic0_mk]
    congr 1
    exact Subtype.ext hE

/-- Pic⁰ of the compact analytic curve and native Pic⁰ agree under a meromorphic-field
isomorphism. The map on degree-zero divisors is the global point equivalence. -/
def analyticToNativePic0Equiv (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x₀ : X) :
    AnalyticPicZero X ≃+ AlgebraicCurve.Pic0 ℂ F :=
  AddEquiv.ofBijective (analyticToNativePic0 e x₀) (analyticToNativePic0_bijective e x₀)

theorem analyticToNativePic0Equiv_mk (e : MeromorphicFunction X ≃ₐ[ℂ] F) (x₀ : X)
    (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticToNativePic0Equiv e x₀ (analyticPicZeroMk D hD) =
      AlgebraicCurve.Pic0.mk (nativeDegreeZeroDivisor e D hD) :=
  analyticToNativePic0_mk e x₀ D hD

end PicardComparison

section Correspondence

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

private theorem analyticCorrespondencePicZero_mk
    (a b : FiniteHolomorphicMap Y X) (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticCorrespondencePicZero a b (analyticPicZeroMk D hD) =
      analyticPicZeroMk (WeilDivisor.pushforward b (divisorPullback a D))
        (by rw [WeilDivisor.degree_pushforward, degree_divisorPullback, hD, mul_zero]) := by
  have ha : WeilDivisor.degree (divisorPullback a D) = 0 := by
    rw [degree_divisorPullback, hD, mul_zero]
  have h := show analyticPicZeroPullback a (analyticPicZeroMk D hD) =
      analyticPicZeroMk (divisorPullback a D) ha by
    apply Subtype.ext
    unfold analyticPicZeroPullback
    let S' := MeromorphicFunction.orderSystem Y
    let T := S'.divisorClass.comp (divisorPullback a)
    have hT (u) : T ((S).principalDivisor u) = 0 :=
      S'.divisorClass_eq_zero_iff.mpr (S'.mem_principalSubgroup.mpr
        ⟨_, MeromorphicFunction.principalDivisor_comap a u.toMul⟩)
    exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass (S) T hT D
  change analyticPicZeroPushforward b (analyticPicZeroPullback a (analyticPicZeroMk D hD)) = _
  rw [h]
  apply Subtype.ext
  unfold analyticPicZeroPushforward
  let S' := MeromorphicFunction.orderSystem Y
  let T := (S).divisorClass.comp (WeilDivisor.pushforward b)
  have hT (u) : T (S'.principalDivisor u) = 0 :=
    (S).divisorClass_eq_zero_iff.mpr (pushforward_principal b u)
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass S' T hT (divisorPullback a D)

end Correspondence

section HeckeComparison

open CongruenceSubgroup Subgroup.CompactifiedQuotient Paper60.Hecke ModularCurve AlgebraicCurve
open scoped MatrixGroups UpperHalfPlane

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "GΔ" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "XΔ" => Subgroup.CompactifiedQuotient GΔ
local notation "F₀" => xHFunctionField N Δ

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem analyticFourierPlace_eq
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH N Δ) F₀) (t : ℍ) :
    analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (ofQuotient (Quotient.mk'' t)) = D.pt t := by
  apply AlgebraicCurve.Place.ext
  ext x
  let e := analyticFourierEquiv N Δ
  change x ∈ ((MeromorphicFunction.place (ofQuotient (Γ := GΔ) (Quotient.mk'' t))).map
    e).integers ↔ x ∈ (D.pt t).toValuationSubring
  rw [TauCeti.Place.mem_integers_map_iff]
  simpa [e] using (analyticFourierEquiv_mem_nativePlace_iff N Δ D (e.symm x) t).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

local instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
local notation "Fℓ" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)

local instance : CompactSpace (Analytic.projectiveGroup (sourceGroup N ℓ Δ)).CompactifiedQuotient := by
  have : (sourceGroup N ℓ Δ).FiniteIndex := by
    unfold sourceGroup
    infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

set_option maxHeartbeats 2000000 in
set_option linter.concreteInstances false in
/-- The analytic good-prime Picard action corresponds to the native transpose.
Moving a representative off the cusps reduces the equality to the weighted interior divisor
comparison. -/
theorem heckePicard_conjugates_transpose
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (e : MeromorphicFunction XΔ ≃ₐ[ℂ] laurentBaseChange ℂ F₀)
    (x₀ : XΔ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH N Δ) F₀)
    (D' : ComplexPlaceDictionaryOf (CohCarrier.GammaH N Δ ⊓ Gamma0 (N * ℓ)) Fℓ)
    (he : ∀ t : ℍ, analyticToNativePlaceEquiv e (ofQuotient (Quotient.mk'' t)) = D.pt t)
    (h₀ : HeckeBetaHDefined N Δ ℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ)
    (hβ : HeckeBetaHBarIntegral ℂ N Δ ℓ)
    [HasPrincipalDivisors ℂ (laurentBaseChange ℂ Fℓ)]
    (hFI : FundamentalIdentityAlong ℂ (heckeAlphaHBar ℂ N Δ ℓ) hα)
    (hfin : FiniteAlong ℂ (heckeBetaHBar ℂ N Δ ℓ))
    (hN : NormFormulaAlong ℂ (heckeBetaHBar ℂ N Δ ℓ) hfin) :
    (analyticToNativePic0Equiv e x₀).toAddMonoidHom.comp (picardAction N ℓ Δ hg) =
      (heckePic0HBarTranspose hα hβ hFI hfin hN).comp (analyticToNativePic0Equiv e x₀).toAddMonoidHom := by
  classical
  change (heckeAlphaHBar ℂ N Δ ℓ).toRingHom.IsIntegral at hα
  change (heckeBetaHBar ℂ N Δ ℓ).toRingHom.IsIntegral at hβ
  let f := analyticToNativePlaceEquiv e
  let a := firstProjection N ℓ Δ
  let b := secondProjection N ℓ Δ hg
  let α := heckeAlphaHBar ℂ N Δ ℓ
  let β := heckeBetaHBar ℂ N Δ ℓ
  let T := (WeilDivisor.pushforward b).comp (divisorPullback a)
  let c := (Set.finite_range (ofCusp (Γ := GΔ))).toFinset
  apply analyticPicZero_hom_ext_off_finite c
  intro E hE hc
  have hpoint (x) (hx : x ∈ E.support) :
      WeilDivisor.pushforward f (T (WeilDivisor.ofPoint x)) =
        heckeDivHBarTranspose hα hβ (WeilDivisor.pushforward f (WeilDivisor.ofPoint x)) := by
    cases x with
    | ofCusp C =>
      exact ((Finset.disjoint_left.mp hc) hx ((Set.Finite.mem_toFinset _).mpr ⟨C, rfl⟩)).elim
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h t =>
        rw [WeilDivisor.pushforward_ofPoint, he t]
        exact heckePointDivisor_eq_transpose_on_interior hg hs D D' h₀ hα hβ f he t
  have hd : WeilDivisor.pushforward f (T E) =
      heckeDivHBarTranspose hα hβ (WeilDivisor.pushforward f E) := by
    let L := (WeilDivisor.pushforward f).comp T
    let R := (heckeDivHBarTranspose hα hβ).comp (WeilDivisor.pushforward f)
    change L E = R E
    have hre : E = ∑ x ∈ E.support, Finsupp.single x (E x) := (Finsupp.sum_single E).symm
    conv_lhs => rw [hre]
    conv_rhs => rw [hre]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    let n : ℤ := E x
    change L (Finsupp.single x n) = R (Finsupp.single x n)
    simp only [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul]
    exact congrArg (n • ·) (hpoint x hx)
  change analyticToNativePic0Equiv e x₀
      (analyticCorrespondencePicZero a b (analyticPicZeroMk E hE)) =
    AlgebraicCurve.Pic0.correspondence α β hα hβ hFI hfin hN
      (analyticToNativePic0Equiv e x₀ (analyticPicZeroMk E hE))
  rw [analyticCorrespondencePicZero_mk, analyticToNativePic0Equiv_mk,
    analyticToNativePic0Equiv_mk, AlgebraicCurve.Pic0.correspondence_mk]
  congr 1
  apply Subtype.ext
  exact hd

set_option maxHeartbeats 1500000 in
/-- The compact analytic Hecke action at a good prime is the native complex
transpose under the canonical Fourier comparison. -/
theorem hecke_fourierPicard_conjugates_transpose
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (x₀ : XΔ) :
    letI := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
    let α := heckeAlphaHBar ℂ N Δ ℓ
    let β := heckeBetaHBar ℂ N Δ ℓ
    let hα := complexHecke_isIntegral N Δ ℓ α
    let hβ := complexHecke_isIntegral N Δ ℓ β
    let hFI := complexHecke_fundamentalIdentityAlong N Δ ℓ α hα
    let hfin := complexHecke_finiteAlong N Δ ℓ β
    let hN := complexHecke_normFormulaAlong N Δ ℓ β hfin
    (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom.comp
        (picardAction N ℓ Δ hg) =
      (heckePic0HBarTranspose hα hβ hFI hfin hN).comp
        (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom := by
  intro α β hα hβ hFI hfin hN
  let := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let Γ := CohCarrier.GammaH N Δ
  let Γ' := Γ ⊓ Gamma0 (N * ℓ)
  have hT : ModularGroup.T ∈ Γ := translation_mem_GammaH N Δ
  have hT' : ModularGroup.T ∈ Γ' := by
    refine ⟨hT, ?_⟩
    change ModularGroup.T ∈ Gamma0 (N * ℓ)
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    exact dvd_zero _
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf Γ hT F₀ rfl
  obtain ⟨D'⟩ := ModularCurve.exists_complexPlaceDictionaryOf Γ' hT' Fℓ rfl
  exact heckePicard_conjugates_transpose N Δ ℓ hg hs (analyticFourierEquiv N Δ) x₀ D D'
    (analyticFourierPlace_eq N Δ D) (complexHecke_betaDefined N Δ ℓ) hα hβ hFI hfin hN

end HeckeComparison

#print axioms analyticFourierPlace_eq
#print axioms heckePicard_conjugates_transpose
#print axioms hecke_fourierPicard_conjugates_transpose
#print axioms analyticToNativePic0Equiv_mk
#print axioms normalizedNativePlaceEquiv_ord
#print axioms analyticToNativePlaceEquiv_ord
#print axioms analyticPicZero_exists_disjoint
#print axioms analyticPicZero_hom_ext_off_finite

end

end Paper60.OggPort
