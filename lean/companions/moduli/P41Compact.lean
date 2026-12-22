import HeckePair

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Paper60.Criterion
open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge Paper60.OggHecke
open ModularCurve AlgebraicCurve Paper60.OggPort.Cauchy
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold Classical

noncomputable section

section Compact
variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {F L : Type} [Field F] [Field L] [Algebra ℂ F] [Algebra ℂ L]
  (e : MeromorphicFunction X ≃ₐ[ℂ] F) (d : MeromorphicFunction Y ≃ₐ[ℂ] L)
  (a : FiniteHolomorphicMap Y X) (φ : F →ₐ[ℂ] L) (hφ : φ.toRingHom.IsIntegral)
  (ha : ∀ f, d (comapₐ a a.holomorphic a.nonconstant f) = φ (e f))

local notation "E" => analyticToNativePlaceEquiv e
local notation "D" => analyticToNativePlaceEquiv d

include ha in
private theorem ord_pull (y : Y) (f : F) :
    (D y).ord (φ f) = (localMultiplicity a y : ℤ) * (E (a y)).ord f := by
  obtain ⟨g, rfl⟩ := e.surjective f
  rw [← ha, analyticToNativePlaceEquiv_ord, analyticToNativePlaceEquiv_ord]
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp
  have hn : comapₐ a a.holomorphic a.nonconstant g ≠ 0 := (map_ne_zero_iff _ (comapₐ a a.holomorphic a.nonconstant).injective).mpr hg
  apply WithTop.coe_injective
  rw [coe_ord_place _ hn, WithTop.coe_mul, coe_ord_place _ hg, comapₐ_apply,
    order_apply, order_apply, meromorphicOrderAt_finitePart_comap, mul_comm]
  simp

include ha in
/-- The order formula identifies the restricted place and the ramification
index on the compact curve, including branch points. -/
theorem compact_projection (y : Y) :
    Place.restrictAlong φ hφ (D y) = E (a y) ∧
    Place.ramificationIndexAlong φ (D y) = localMultiplicity a y := by
  have hor (f : F) := ord_pull e d a φ ha y f
  simp_rw [Place.ord_restrictAlong φ hφ] at hor
  have hp : (0 : ℤ) < Place.ramificationIndexAlong φ (D y) := by
    let _ := algebraAlong φ
    have _ := isIntegral_along φ hφ
    exact Nat.cast_pos.mpr ((D y).ramificationIndex_pos (F := F))
  have hq : (0 : ℤ) < localMultiplicity a y := Nat.cast_pos.mpr (localMultiplicity_pos a y)
  have he : Place.restrictAlong φ hφ (D y) = E (a y) := by
    apply Place.ext
    ext f
    simp only [Place.mem_iff_adicValuation_le_one, Place.adicValuation_le_one_iff]
    rw [← mul_nonneg_iff_of_pos_left hp, hor f, mul_nonneg_iff_of_pos_left hq]
  refine ⟨he, ?_⟩
  have h := hor ((E (a y)).uniformizer ^ 1)
  rw [he, Place.ord_uniformizer_pow, Nat.cast_one, mul_one, mul_one] at h
  exact Int.ofNat_injective h

include ha in
theorem compact_pullback [HasPrincipalDivisors ℂ L] (A : WeilDivisor X) :
    (divisorPullback a A).mapDomain D = Divisor.pullbackAlong φ hφ (A.mapDomain E) := by
  apply Finsupp.ext
  intro w
  obtain ⟨y, rfl⟩ := (D).surjective w
  obtain ⟨hr, hm⟩ := compact_projection e d a φ hφ ha y
  rw [Divisor.pullbackAlong_apply, hr, hm, Finsupp.mapDomain_apply_of_injective (E).injective,
    Finsupp.mapDomain_apply_of_injective (D).injective]
  rfl

include ha in
theorem compact_pushforward (A : WeilDivisor Y) :
    (WeilDivisor.pushforward a A).mapDomain E =
      Divisor.pushforwardAlong φ hφ (A.mapDomain D) := by
  change (A.mapDomain (a : Y → X)).mapDomain E = _
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add A B hA hB => rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add, map_add, hA, hB]
  | single y n =>
    have hdeg : (Place.restrictAlong φ hφ (D y)).deg * Place.inertiaDegAlong φ hφ (D y) =
        (D y).deg := by
      let _ := algebraAlong φ
      have _ := isScalarTower_along φ
      have _ := isIntegral_along φ hφ
      exact (D y).deg_restrict_mul_inertiaDeg (F := F)
    have hr := (compact_projection e d a φ hφ ha y).1
    rw [hr, analyticToNativePlaceEquiv_degree, analyticToNativePlaceEquiv_degree, one_mul] at hdeg
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Divisor.pushforwardAlong_single, hr, hdeg, Nat.cast_one, mul_one]

end Compact
end
end Paper60.Criterion
