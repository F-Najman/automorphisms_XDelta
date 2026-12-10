import DivisorRigidity
import HeckeFibres
import TauCeti.FieldTheory.FunctionField.Divisor.Norm

/-! The action of finite holomorphic correspondences on degree-zero divisor classes. -/

namespace Paper60.GonalityBridge

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

open MeromorphicFunction in
private theorem meromorphicFinite (f : FiniteHolomorphicMap X Y) :
    let := (comapₐ f f.holomorphic f.nonconstant).toRingHom.toAlgebra
    FiniteDimensional (MeromorphicFunction Y) (MeromorphicFunction X) := by
  let := (comapₐ f f.holomorphic f.nonconstant).toRingHom.toAlgebra
  obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := Y)
  let := ((comapₐ β β.holomorphic β.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  let := ((comapₐ (β.comp f) (β.comp f).holomorphic (β.comp f).nonconstant).comp
    ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  let : IsScalarTower (RatFunc ℂ) (MeromorphicFunction Y) (MeromorphicFunction X) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change comapₐ (β.comp f) (β.comp f).holomorphic (β.comp f).nonconstant (ratFuncEquiv r) =
        comapₐ f f.holomorphic f.nonconstant (comapₐ β β.holomorphic β.nonconstant (ratFuncEquiv r))
      exact DFunLike.congr_fun
        (comapₐ_comp f f.holomorphic f.nonconstant β.holomorphic β.nonconstant
          (β.comp f).nonconstant) _
  let := finiteDimensional_ratFunc (β.comp f) rfl
  exact Module.Finite.of_restrictScalars_finite (RatFunc ℂ)
    (MeromorphicFunction Y) (MeromorphicFunction X)

open MeromorphicFunction in
private theorem transportPrincipal (u : Additive (MeromorphicFunction X)ˣ) :
    WeilDivisor.pushforward (placeEquiv (X := X)) ((orderSystem X).principalDivisor u) =
      Divisor.principal isFunctionField u.toMul := by
  apply WeilDivisor.ext
  intro P
  obtain ⟨x, rfl⟩ := (placeEquiv (X := X)).surjective P
  rw [← WeilDivisor.coeff_pullback (placeEquiv (X := X)).injective,
    WeilDivisor.pullback_pushforward, Divisor.coeff_principal]
  apply WithTop.coe_injective
  exact (coe_coeff_principalDivisor_orderSystem u x).trans
    (coe_ord_place x (Units.ne_zero _)).symm

open MeromorphicFunction in
/-- Analytic divisor pushforward preserves principality by the function-field norm. -/
theorem pushforward_principal (f : FiniteHolomorphicMap X Y)
    (u : Additive (MeromorphicFunction X)ˣ) :
    WeilDivisor.pushforward f ((orderSystem X).principalDivisor u) ∈
      (orderSystem Y).principalSubgroup := by
  let K := MeromorphicFunction Y
  let L := MeromorphicFunction X
  let : Algebra K L := (comapₐ f f.holomorphic f.nonconstant).toRingHom.toAlgebra
  let : IsScalarTower ℂ K L :=
    IsScalarTower.of_algebraMap_eq fun c => ((comapₐ f f.holomorphic f.nonconstant).commutes c).symm
  let : FiniteDimensional K L := meromorphicFinite f
  let e := placeEquiv (X := X)
  let e' := placeEquiv (X := Y)
  have hrestrict (x : X) : (e x).restrict ℂ K = e' (f x) := by
    refine (Place.restrict_eq_iff_exists_ord_eq ℂ K (e x) (e' (f x))).mpr
      ⟨localMultiplicity f x, localMultiplicity_pos f x, ?_⟩
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    change (place x).ord (comapₐ f f.holomorphic f.nonconstant r) =
      (localMultiplicity f x : ℤ) * (place (f x)).ord r
    rw [← WithTop.coe_inj, WithTop.coe_mul, coe_ord_place x (map_ne_zero _ |>.mpr hr),
      coe_ord_place (f x) hr]
    change order x (comapₐ f f.holomorphic f.nonconstant r) =
      (localMultiplicity f x : WithTop ℤ) * order (f x) r
    simpa [comapₐ_apply, order_apply, mul_comm] using
      meromorphicOrderAt_finitePart_comap f f.holomorphic f.nonconstant r x
  have hdegree (x : X) : Place.relativeDegree ℂ K (e x) = 1 := by
    have h := Place.degree_eq_degree_restrict_mul_relativeDegree (k := ℂ) (F := K) (e x)
    rw [hrestrict] at h
    change (place x).degree = (place (f x)).degree * _ at h
    simpa only [degree_place, one_mul] using h.symm
  have hnorm (D : WeilDivisor X) :
      WeilDivisor.pushforward e' (WeilDivisor.pushforward f D) =
        Divisor.norm ℂ K (WeilDivisor.pushforward e D) := by
    induction D using WeilDivisor.induction_add_ofPoint with
    | zero => simp
    | add_ofPoint D x =>
      simp only [map_add, WeilDivisor.pushforward_ofPoint, Divisor.norm_ofPoint, hdegree,
        hrestrict, Nat.cast_one, one_zsmul, add_right_cancel_iff]
  let v : Kˣ := Units.map (Algebra.norm K : L →* K) u.toMul
  refine (orderSystem Y).mem_principalSubgroup.mpr ⟨Additive.ofMul v, ?_⟩
  apply Function.LeftInverse.injective (WeilDivisor.pullback_pushforward e'.injective)
  rw [hnorm, transportPrincipal, transportPrincipal, Divisor.norm_principal]
  rfl

/-- The degree-zero subgroup of TauCeti's analytic divisor class group. -/
abbrev AnalyticPicZero (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] :=
  (MeromorphicFunction.orderSystem X).picZero (fun _ => 1)
    MeromorphicFunction.orderSystem_isUnweightedDegreeZero

private def analyticPicZeroMap (F : WeilDivisor X →+ WeilDivisor Y)
    (hprincipal : ∀ u, F ((MeromorphicFunction.orderSystem X).principalDivisor u) ∈
      (MeromorphicFunction.orderSystem Y).principalSubgroup)
    (hdegree : ∀ D, WeilDivisor.degree D = 0 → WeilDivisor.degree (F D) = 0) :
    AnalyticPicZero X →+ AnalyticPicZero Y := by
  let S := MeromorphicFunction.orderSystem X
  let S' := MeromorphicFunction.orderSystem Y
  let lift := WeilDivisor.OrderSystem.ClassGroup.lift S (S'.divisorClass.comp F)
    (fun u => S'.divisorClass_eq_zero_iff.mpr (hprincipal u))
  refine ((lift.comp (AnalyticPicZero X).subtype).codRestrict (AnalyticPicZero Y) ?_)
  intro C
  obtain ⟨D, hD⟩ := S.divisorClass_surjective C.val
  have hC := C.property
  change C.val ∈ AnalyticPicZero X at hC
  rw [← hD] at hC
  have hD₀ : WeilDivisor.degree D = 0 := by
    change S.unweightedDegreeClass MeromorphicFunction.orderSystem_isUnweightedDegreeZero
      (S.divisorClass D) = 0 at hC
    rw [WeilDivisor.OrderSystem.unweightedDegreeClass_divisorClass] at hC
    exact hC
  change lift C.val ∈ AnalyticPicZero Y
  rw [← hD]
  change WeilDivisor.OrderSystem.ClassGroup.lift S _ _ (S.divisorClass D) ∈ AnalyticPicZero Y
  rw [WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass]
  change S'.unweightedDegreeClass MeromorphicFunction.orderSystem_isUnweightedDegreeZero
    (S'.divisorClass (F D)) = 0
  rw [WeilDivisor.OrderSystem.unweightedDegreeClass_divisorClass]
  exact hdegree D hD₀

/-- Pushforward on degree-zero divisor classes along a finite holomorphic map. -/
def analyticPicZeroPushforward (f : FiniteHolomorphicMap X Y) :
    AnalyticPicZero X →+ AnalyticPicZero Y :=
  analyticPicZeroMap (WeilDivisor.pushforward f) (pushforward_principal f) fun D hD => by
    rw [WeilDivisor.degree_pushforward, hD]

/-- Pullback on degree-zero divisor classes along a finite holomorphic map. -/
def analyticPicZeroPullback (f : FiniteHolomorphicMap X Y) :
    AnalyticPicZero Y →+ AnalyticPicZero X :=
  analyticPicZeroMap (divisorPullback f)
    (fun u => (MeromorphicFunction.orderSystem X).mem_principalSubgroup.mpr
      ⟨_, MeromorphicFunction.principalDivisor_comap f u.toMul⟩)
    (fun D hD => by rw [degree_divisorPullback, hD, mul_zero])

/-- The endomorphism on degree-zero classes induced by a finite holomorphic span. -/
def analyticCorrespondencePicZero (a b : FiniteHolomorphicMap Y X) :
    AnalyticPicZero X →+ AnalyticPicZero X :=
  (analyticPicZeroPushforward b).comp (analyticPicZeroPullback a)

private def biholomorphFinite (u : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X X (⊤ : ℕ∞)) :
    FiniteHolomorphicMap X X :=
  FiniteHolomorphicMap.ofMDifferentiable (u.mdifferentiable (by simp)) (by
    obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := X)
    obtain ⟨x, y, hxy⟩ := β.nonconstant
    exact ⟨x, y, fun h => hxy (congrArg β (u.injective h))⟩)

/-- The pushforward endomorphism on degree-zero classes induced by a biholomorphism. -/
def analyticBiholomorphPicZero (u : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X X (⊤ : ℕ∞)) :
    AnalyticPicZero X →+ AnalyticPicZero X :=
  analyticPicZeroPushforward (biholomorphFinite u)

private def analyticDegreeZeroClass (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    AnalyticPicZero X :=
  ⟨(MeromorphicFunction.orderSystem X).divisorClass D, by
    change (MeromorphicFunction.orderSystem X).unweightedDegreeClass
      MeromorphicFunction.orderSystem_isUnweightedDegreeZero
      ((MeromorphicFunction.orderSystem X).divisorClass D) = 0
    rw [WeilDivisor.OrderSystem.unweightedDegreeClass_divisorClass, hD]⟩

private theorem analyticPicZeroMap_class (F : WeilDivisor X →+ WeilDivisor Y)
    (hprincipal : ∀ u, F ((MeromorphicFunction.orderSystem X).principalDivisor u) ∈
      (MeromorphicFunction.orderSystem Y).principalSubgroup)
    (hdegree : ∀ D, WeilDivisor.degree D = 0 → WeilDivisor.degree (F D) = 0)
    (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticPicZeroMap F hprincipal hdegree (analyticDegreeZeroClass D hD) =
      analyticDegreeZeroClass (F D) (hdegree D hD) := by
  apply Subtype.ext
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass
    (MeromorphicFunction.orderSystem X)
    ((MeromorphicFunction.orderSystem Y).divisorClass.comp F)
    (fun u => (MeromorphicFunction.orderSystem Y).divisorClass_eq_zero_iff.mpr (hprincipal u)) D

private theorem analyticCorrespondencePicZero_class (a b : FiniteHolomorphicMap Y X)
    (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticCorrespondencePicZero a b (analyticDegreeZeroClass D hD) =
      analyticDegreeZeroClass (WeilDivisor.pushforward b (divisorPullback a D))
        (by rw [WeilDivisor.degree_pushforward, degree_divisorPullback, hD, mul_zero]) := by
  unfold analyticCorrespondencePicZero analyticPicZeroPushforward analyticPicZeroPullback
  simp only [AddMonoidHom.comp_apply, analyticPicZeroMap_class]

private theorem analyticBiholomorphPicZero_class
    (u : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X X (⊤ : ℕ∞))
    (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticBiholomorphPicZero u (analyticDegreeZeroClass D hD) =
      analyticDegreeZeroClass (WeilDivisor.pushforward u D)
        (by rw [WeilDivisor.degree_pushforward, hD]) := by
  unfold analyticBiholomorphPicZero analyticPicZeroPushforward
  rw [analyticPicZeroMap_class]
  rfl

/-- If the twisted actions on Pic⁰ agree, a finite holomorphic span with first degree less than
half the gonality obeys the corresponding pointwise divisor identity. -/
theorem twisted_correspondence_eq_of_picZero_comp_eq
    (a b : FiniteHolomorphicMap Y X)
    (u v : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X X (⊤ : ℕ∞))
    (hcomp : (analyticCorrespondencePicZero a b).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (analyticCorrespondencePicZero a b))
    (hgon : 2 * RiemannSurface.degree a < gonality ℂ (MeromorphicFunction X)) :
    ∀ P, correspondencePointDivisor a b (u P) =
      WeilDivisor.pushforward v (correspondencePointDivisor a b P) := by
  apply twisted_correspondence_eq_of_divisorClass_eq (correspondencePointDivisor a b)
    u.toEquiv v.toEquiv (RiemannSurface.degree a)
    (correspondencePointDivisor_nonneg a b) (degree_correspondencePointDivisor a b)
    (finite_reverse_support_correspondencePointDivisor a b) _ hgon
  intro P Q
  let c := analyticDegreeZeroClass (WeilDivisor.pointDifference P Q)
    (WeilDivisor.degree_pointDifference P Q)
  have hc := DFunLike.congr_fun hcomp c
  simp only [AddMonoidHom.comp_apply, c, analyticCorrespondencePicZero_class,
    analyticBiholomorphPicZero_class] at hc
  have hc' := congrArg Subtype.val hc
  change (MeromorphicFunction.orderSystem X).divisorClass
      (correspondencePointDivisor a b (u P) - correspondencePointDivisor a b (u Q)) =
    (MeromorphicFunction.orderSystem X).divisorClass
      (WeilDivisor.pushforward v (correspondencePointDivisor a b P -
        correspondencePointDivisor a b Q))
  simpa only [analyticDegreeZeroClass, WeilDivisor.pointDifference, map_sub,
    WeilDivisor.pushforward_ofPoint, correspondencePointDivisor] using hc'

#print axioms pushforward_principal
#print axioms analyticCorrespondencePicZero
#print axioms analyticBiholomorphPicZero
#print axioms twisted_correspondence_eq_of_picZero_comp_eq

end

end Paper60.GonalityBridge
