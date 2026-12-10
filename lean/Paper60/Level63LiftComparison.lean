import Paper60.Level63Lifts
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-! Reconstruction of biholomorphisms and the lifting criterion for the level-63 cover. -/

namespace Paper60
namespace MeromorphicComparison

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff OnePoint

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

variable (e : MeromorphicFunction Y ≃ₐ[ℂ] MeromorphicFunction X)

/-- The map of points contravariantly induced on the normalized places. -/
def points : X ≃ Y := placeEquiv.trans ((Place.mapEquiv e.symm).trans placeEquiv.symm)

theorem place_points (x : X) : place (points e x) = (place x).map e.symm :=
  place_placeEquiv_symm _

theorem order_points (x : X) (f : MeromorphicFunction Y) :
    order (points e x) f = order x (e f) := by
  by_cases hf : f = 0
  · simp [hf]
  rw [← coe_ord_place _ hf, ← coe_ord_place _ ((map_ne_zero e).mpr hf),
    place_points, Place.ord_map, AlgEquiv.symm_symm]

/-- Pullback under the induced point map agrees with the field isomorphism, at poles as
well as at finite values. -/
theorem apply_points (x : X) (f : MeromorphicFunction Y) : f (points e x) = e f x := by
  by_cases hp : f (points e x) = (∞ : OnePoint ℂ)
  · rw [hp]
    exact (order_neg_iff.mp ((order_points e x f) ▸ order_neg_iff.mpr hp)).symm
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hval : f (points e x) = (c : OnePoint ℂ) := hc.symm
  have hz : (f - algebraMap ℂ _ c) (points e x) = ((0 : ℂ) : OnePoint ℂ) := by
    simpa using sub_apply_of_eq_coe hval (congrFun (coe_algebraMap c) (points e x))
  have hz' := order_pos_iff.mp ((order_points e x _) ▸ order_pos_iff.mpr hz)
  rw [map_sub, e.commutes] at hz'
  have hv := add_apply_of_eq_coe hz' (congrFun (coe_algebraMap c) x)
  rw [sub_add_cancel, zero_add] at hv
  exact hval.trans hv.symm

/-- All meromorphic functions together embed a compact Riemann surface in a product of spheres. -/
theorem isEmbedding_evaluation : Topology.IsEmbedding
    (fun x : X => fun f : MeromorphicFunction X => f x) := by
  have hc : Continuous (fun x : X => fun f : MeromorphicFunction X => f x) :=
    continuous_pi fun f => f.continuous
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro x y heq
  by_contra h
  obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne h
  exact hf (congrFun heq f)

theorem continuous_points : Continuous (points e) := by
  apply (isEmbedding_evaluation (X := Y)).continuous_iff.mpr
  apply continuous_pi
  intro f
  change Continuous (fun x => f (points e x))
  simpa only [apply_points] using (show Continuous (fun x => e f x) from (e f).continuous)

/-- At each point some global meromorphic function is a holomorphic local coordinate. -/
theorem exists_meromorphic_localCoordinate (y : Y) :
    ∃ f : MeromorphicFunction Y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 f y := by
  obtain ⟨f, hf⟩ := order_surjective y 1
  have hv : f y = ((0 : ℂ) : OnePoint ℂ) := order_pos_iff.mp (hf ▸ zero_lt_one)
  have hne : ∃ a b, f a ≠ f b := by
    by_contra! h
    have hz : f = 0 := MeromorphicFunction.ext fun z => by simpa using (h z y).trans hv
    simp [hz] at hf
  have h := order_sub_algebraMap_eq_localMultiplicity hne hv
  rw [map_zero, sub_zero, hf] at h
  apply Exists.intro f
  apply (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt (.of_forall fun z => f.mdifferentiable z)).mp
  exact_mod_cast h.symm

theorem mdifferentiable_points : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (points e) := by
  intro x
  obtain ⟨f, hf⟩ := exists_meromorphic_localCoordinate (points e x)
  have hcomp : (⇑f ∘ points e) = ⇑(e f) := funext fun z => apply_points e z f
  have hc : ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ) 1 (⇑f ∘ points e) Set.univ x := by
    rw [hcomp]
    exact ((e f).mdifferentiable.contMDiff.contMDiffAt).contMDiffWithinAt
  have hm := ContMDiffWithinAt.of_comp_isLocalDiffeomorph hf
    (continuous_points e).continuousAt.continuousWithinAt hc
  exact (contMDiffWithinAt_univ.mp hm).mdifferentiableAt one_ne_zero

/-- A complex isomorphism of meromorphic function fields determines a biholomorphism. -/
def biholomorph : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y where
  toEquiv := points e
  contMDiff_toFun := (mdifferentiable_points e).contMDiff
  contMDiff_invFun := (mdifferentiable_points e.symm).contMDiff

theorem comap_biholomorph : comapAlgEquiv (biholomorph e) = e := by
  ext f x
  exact apply_points e x f

/-- Biholomorphisms of compact Riemann surfaces correspond contravariantly to the
isomorphisms of their meromorphic function fields over the constants. -/
def comapEquiv : (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) ≃ (MeromorphicFunction Y ≃ₐ[ℂ] MeromorphicFunction X) where
  toFun := comapAlgEquiv
  invFun := biholomorph
  right_inv := comap_biholomorph
  left_inv u := by
    apply Diffeomorph.ext
    intro x
    by_contra h
    obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne h
    exact hf (apply_points (comapAlgEquiv u) x f)

end
end MeromorphicComparison

namespace Level63

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

abbrev BaseCurve := Analytic.Curve (CongruenceSubgroup.Gamma0 63)
abbrev CoverCurve := Analytic.Curve (gammaDelta 63 delta63)

private noncomputable instance : CompactSpace BaseCurve :=
  (CongruenceSubgroup.Gamma0 63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private noncomputable instance : CompactSpace CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Actual biholomorphic lifts to the exceptional modular curve. -/
def CurveLifts (a : Analytic.Aut (CongruenceSubgroup.Gamma0 63)) :=
  {u : Analytic.Aut (gammaDelta 63 delta63) //
    ∀ x : CoverCurve, level63Forgetful (u x) = a (level63Forgetful x)}

theorem commutes_iff_pullback_commutes (a : Analytic.Aut (CongruenceSubgroup.Gamma0 63))
    (u : Analytic.Aut (gammaDelta 63 delta63)) :
    (∀ x : CoverCurve, level63Forgetful (u x) = a (level63Forgetful x)) ↔
      ∀ f : BaseField, comapAlgEquiv u (pullback f) = pullback (comapAlgEquiv a f) := by
  constructor
  · intro h f
    apply MeromorphicFunction.ext
    intro x
    exact congrArg f (h x)
  · intro h x
    by_contra hn
    obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne hn
    exact hf (congrArg (fun t : CoverField => t x) (h f))

/-- The correspondence of field and curve automorphisms respects the forgetful map. -/
noncomputable def curveLiftsEquiv (a : Analytic.Aut (CongruenceSubgroup.Gamma0 63)) :
    CurveLifts a ≃ DoubleCover.GeometricLifts CoverField (comapAlgEquiv a) :=
  Equiv.subtypeEquiv (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve))
    (commutes_iff_pullback_commutes a)

/-- A nonsquare meromorphic function on the base, of even order everywhere,
controls lifts of actual biholomorphisms. A liftable biholomorphism has exactly two lifts. -/
theorem biholomorphic_lifting :
    ∃ d : BaseField, ¬ IsSquare d ∧ Nonempty (CoverField ≃ₐ[BaseField] DoubleCover.Cover d) ∧
      (∀ y : BaseCurve, ∃ n : ℤ, order y d = ((n + n : ℤ) : WithTop ℤ)) ∧
      ∀ a : Analytic.Aut (CongruenceSubgroup.Gamma0 63),
        (Nonempty (CurveLifts a) ↔ IsSquare (comapAlgEquiv a d / d)) ∧
        (IsSquare (comapAlgEquiv a d / d) → Nat.card (CurveLifts a) = 2) := by
  obtain ⟨d, hn, ⟨p⟩, hall⟩ := functionField_lifting
  refine ⟨d, hn, ⟨p⟩, even_order_of_kummer_presentation p, fun a => ?_⟩
  obtain ⟨hiff, hcard⟩ := hall (comapAlgEquiv a)
  exact ⟨(curveLiftsEquiv a).nonempty_congr.trans hiff,
    fun hs => (Nat.card_congr (curveLiftsEquiv a)).trans (hcard hs)⟩

/-- In particular, the deck group of the level-63 morphism has order two. -/
theorem card_deck : Nat.card (CurveLifts (Diffeomorph.refl _ _ _)) = 2 := by
  obtain ⟨d, hn, _, _, h⟩ := biholomorphic_lifting
  have hd : d ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  apply (h _).2
  have heq : comapAlgEquiv (Diffeomorph.refl _ _ _) d = d := by
    apply MeromorphicFunction.ext
    intro x
    rfl
  rw [heq, div_self hd]
  exact ⟨1, (one_mul 1).symm⟩

end Level63
end Paper60
