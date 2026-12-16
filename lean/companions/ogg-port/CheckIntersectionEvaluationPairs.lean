import CheckIntersectionEvaluationFrame

/-! # Evaluation of two correspondences in both orientations

The local contribution along a two-step path is the terminal value of
the differential times the two ratios of coordinate derivatives. One
frame works for both ordered pairs of legs.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Paper60.OggHecke

noncomputable section

attribute [local instance] IsCurveOver.toHasPrincipalDivisors

section General

variable {K F T R : Type} [Field K] [Field F] [Field T] [Field R]
  [Algebra K F] [Algebra K T] [Algebra K R]

/-- The contribution of a path from x through w and z to the evaluation
of the composite on a differential. -/
def pairTerm (φ ψ : F →ₐ[K] T) (hψ : ψ.toRingHom.IsIntegral)
    (η θ : F →ₐ[K] R) (hθ : θ.toRingHom.IsIntegral)
    (x : Place K F) (w : Place K T) (z : Place K R) (ω : Ω[F⁄K]) : K :=
  let y := Place.restrictAlong ψ hψ w
  let t := Place.restrictAlong θ hθ z
  value t ω * (value z (Differential.pullbackAlong θ t.dCoord) /
    value z (Differential.pullbackAlong η y.dCoord)) *
      (value w (Differential.pullbackAlong ψ y.dCoord) /
        value w (Differential.pullbackAlong φ x.dCoord))

/-- All four maps are unramified along every two-step path starting at x. -/
structure UnramifiedPair [IsCurveOver K T] [IsCurveOver K R]
    (φ ψ : F →ₐ[K] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (η θ : F →ₐ[K] R) (hη : η.toRingHom.IsIntegral) (x : Place K F) : Prop where
  first : ∀ w ∈ Place.fiberAlong φ hφ x, Place.ramificationIndexAlong φ w = 1
  second : ∀ w ∈ Place.fiberAlong φ hφ x, Place.ramificationIndexAlong ψ w = 1
  third : ∀ w ∈ Place.fiberAlong φ hφ x,
    ∀ z ∈ Place.fiberAlong η hη (Place.restrictAlong ψ hψ w), Place.ramificationIndexAlong η z = 1
  fourth : ∀ w ∈ Place.fiberAlong φ hφ x,
    ∀ z ∈ Place.fiberAlong η hη (Place.restrictAlong ψ hψ w), Place.ramificationIndexAlong θ z = 1

variable [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [IsCurveOver K T] [IsCurveOver K R]
    (hfg : ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
    (φ ψ : F →ₐ[K] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong K φ) (hfψ : FiniteAlong K ψ)
    (η θ : F →ₐ[K] R) (hη : η.toRingHom.IsIntegral) (hθ : θ.toRingHom.IsIntegral)
    (hfη : FiniteAlong K η) (hfθ : FiniteAlong K θ)

include hfg hfφ hfψ in
private theorem exists_good_fibre_off (B : Finset (Place K F)) :
    ∃ C : Finset (Place K F), ∀ x ∉ C, ∀ w ∈ Place.fiberAlong φ hφ x,
      Place.ramificationIndexAlong φ w = 1 ∧ Place.ramificationIndexAlong ψ w = 1 ∧
        Place.restrictAlong ψ hψ w ∉ B := by
  classical
  obtain ⟨A, hA⟩ := exists_unramified_off hfg φ hφ hfφ
  obtain ⟨D, hD⟩ := exists_unramified_off hfg ψ hψ hfψ
  refine ⟨A ∪ ((D ∪ B).biUnion (Place.fiberAlong ψ hψ)).image (Place.restrictAlong φ hφ), ?_⟩
  intro x hx w hw
  obtain ⟨hxA, hxD⟩ := Finset.notMem_union.mp hx
  have hn : Place.restrictAlong ψ hψ w ∉ D ∪ B := by
    intro hy
    apply hxD
    exact Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr
      ⟨_, hy, Place.mem_fiberAlong.mpr rfl⟩, Place.mem_fiberAlong.mp hw⟩
  obtain ⟨hyD, hyB⟩ := Finset.notMem_union.mp hn
  exact ⟨hA x hxA w hw, hD _ hyD w (Place.mem_fiberAlong.mpr rfl), hyB⟩

include hfg hfφ hfψ hfη hfθ hθ in
theorem exists_unramified_pair_off :
    ∃ B : Finset (Place K F), ∀ x ∉ B, UnramifiedPair φ ψ hφ hψ η θ hη x := by
  obtain ⟨A, hA⟩ := exists_good_fibre_off hfg η θ hη hθ hfη hfθ ∅
  obtain ⟨B, hB⟩ := exists_good_fibre_off hfg φ ψ hφ hψ hfφ hfψ A
  refine ⟨B, fun x hx => ?_⟩
  have h := hB x hx
  exact ⟨fun w hw => (h w hw).1, fun w hw => (h w hw).2.1,
    fun w hw z hz => (hA _ (h w hw).2.2 z hz).1,
    fun w hw z hz => (hA _ (h w hw).2.2 z hz).2.1⟩

include hfg hfφ hfψ hfη hfθ in
/-- Simultaneous avoidance of all branch values along both families
of paths, with any additional finite exclusion set. -/
theorem exists_frame_unramified_pairs [HasCanonicalDivisor (K := K) (F := F)]
    (s : Finset (Place K F)) :
    ∃ f : Frame K F (genus K F), (∀ i, f.point i ∉ s) ∧
      (∀ i, UnramifiedPair φ ψ hφ hψ η θ hη (f.point i)) ∧
      (∀ i, UnramifiedPair ψ φ hψ hφ θ η hθ (f.point i)) := by
  classical
  obtain ⟨A, hA⟩ := exists_unramified_pair_off hfg φ ψ hφ hψ hfφ hfψ η θ hη hθ hfη hfθ
  obtain ⟨B, hB⟩ := exists_unramified_pair_off hfg ψ φ hψ hφ hfψ hfφ θ η hθ hη hfθ hfη
  obtain ⟨f, hf⟩ := exists_frame_avoiding hfg (s ∪ (A ∪ B))
  refine ⟨f, fun i => (Finset.notMem_union.mp (hf i)).1, ?_, ?_⟩
  · exact fun i => hA _ (Finset.notMem_union.mp (Finset.notMem_union.mp (hf i)).2).1
  · exact fun i => hB _ (Finset.notMem_union.mp (Finset.notMem_union.mp (hf i)).2).2

end General

section Complex

variable {F T R : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [Field R] [Algebra ℂ R] [IsCurveOver ℂ R]

/-- Trace of the composite as a sum over frame points, then over the first
and second fibres. The individual terms contain no differential traces. -/
theorem Frame.trace_correspondence_mul_triple {n : ℕ} (f : Frame ℂ F n)
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
    (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ)
    (η θ : F →ₐ[ℂ] R) (hη : η.toRingHom.IsIntegral) (hθ : θ.toRingHom.IsIntegral)
    (hfη : FiniteAlong ℂ η) (hfθ : FiniteAlong ℂ θ)
    (hun : ∀ i, UnramifiedPair φ ψ hφ hψ η θ hη (f.point i)) :
    LinearMap.trace ℂ _
      (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ *
        regularDifferentialCorrespondence F R hfg η θ hη hθ hfθ) =
      ∑ i, ∑ w ∈ Place.fiberAlong φ hφ (f.point i),
        ∑ z ∈ Place.fiberAlong η hη (Place.restrictAlong ψ hψ w),
          pairTerm φ ψ hψ η θ hθ (f.point i) w z (f.basis i) := by
  rw [f.trace_correspondence_mul hfg φ ψ hφ hψ hfφ hfψ η θ hη hθ hfθ
    (fun i => (hun i).first)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w hw => ?_
  let y := Place.restrictAlong ψ hψ w
  have hp := value_pullback hfg ψ hψ hfψ w
    (regularDifferentialCorrespondence F R hfg η θ hη hθ hfθ (f.basis i))
  change value w (Differential.pullbackAlong ψ (Differential.correspondence η θ (f.basis i))) =
    value y (Differential.correspondence η θ (f.basis i)) *
      value w (Differential.pullbackAlong ψ y.dCoord) at hp
  rw [hp, value_correspondence_of_unramified hfg η hη hfη θ hθ hfθ y
    ((hun i).third w hw), Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [value_pullback hfg θ hθ hfθ z (f.basis i)]
  simp only [pairTerm, y, div_eq_mul_inv, mul_assoc]

end Complex

#print axioms exists_unramified_pair_off
#print axioms exists_frame_unramified_pairs
#print axioms Frame.trace_correspondence_mul_triple

end
end Paper60.OggPort.Cauchy
