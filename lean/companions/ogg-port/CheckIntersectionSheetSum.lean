import CheckIntersectionGeneric

/-! # The correction terms on individual sheets

For a fixed endpoint of a path, group the contributions by the intermediate
point in the analytic fibre. Only unramified points can contribute. Hence
summing over the fibre multiset counts each nonzero term once.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

private theorem sum_paths_at {W Y S : Type} [DecidableEq S]
    (p : W ≃ Y) (F : Finset W) (G : W → Finset W) (H : Finset Y)
    (b : Y → S) (x : S) (z : Y) (f : W → W → ℂ)
    (hF : ∀ w, w ∈ F ↔ x = b (p w)) (hG : ∀ w ∈ F, p.symm z ∈ G w ↔ p w ∈ H) :
    (∑ w ∈ F, ∑ Z ∈ G w, Finsupp.single (p Z) (f w Z) z) =
      ∑ q ∈ H, if x = b q then f (p.symm q) (p.symm z) else 0 := by
  classical
  have hi (w : W) (hw : w ∈ F) :
      (∑ Z ∈ G w, Finsupp.single (p Z) (f w Z) z) =
        if p w ∈ H then f w (p.symm z) else 0 := by
    simp only [Finsupp.single_apply, ← p.eq_symm_apply, Finset.sum_ite_eq',
      hG w hw]
  rw [Finset.sum_congr rfl hi, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ => p w) ?_ (fun _ _ _ _ h => p.injective h) ?_ ?_
  · intro w hw
    obtain ⟨hwF, hwH⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwH, (hF w).mp hwF⟩
  · intro q hq
    refine ⟨p.symm q, ?_, p.apply_symm_apply q⟩
    rw [Finset.mem_filter, hF, p.apply_symm_apply]
    exact (Finset.mem_filter.mp hq).symm
  · intro w _
    rw [p.symm_apply_apply]

private theorem sum_fiberMultiset_of_unramified_support {X Y : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (a : FiniteHolomorphicMap Y X) (x : X) (r : Y → ℂ)
    (hu : ∀ q, r q ≠ 0 → localMultiplicity a q = 1) :
    ((fiberMultiset a x).map r).sum = ∑ q ∈ (a.finite_fiber x).toFinset, r q := by
  rw [fiberMultiset_eq_sum (a.finite_fiber x), ← Multiset.coe_mapAddMonoidHom,
    map_sum, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_replicate, Multiset.sum_replicate]
  by_cases h : r q = 0
  · rw [h, smul_zero]
  · rw [hu q h, one_smul]

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "topPt" => AlgebraicCurve.Place ℂ Lc
local notation "E" => analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
local notation "P" => heckeSourcePoint N Δ ℓ hg

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Count a path on the sheet through its intermediate point. The
injectivity of the frame makes the contributing index unique. -/
theorem exists_sheetSum {n : ℕ} (f : Frame ℂ Fc n) (T : Finset topPt)
    (φ ψ η θ : Fc →ₐ[ℂ] Lc) (b : Y → X) (a : FiniteHolomorphicMap Y X) (A : Y → X)
    (h : ∀ i, GenericPair N Δ ℓ hg T φ ψ η b a A (f.point i))
    (hu : ∀ w, GenericTop N Δ ℓ hg T w → localMultiplicity a (P w) = 1) :
    ∃ r : Y → Y → ℂ,
      (∀ z, pathPoles f P φ ψ (I φ) (I ψ) η θ (I η) (I θ) z =
        ((fiberMultiset a (A z)).map (r z)).sum) ∧
      (∀ z q, a q = A z → (∀ i, f.point i ≠ E (b q)) → r z q = 0) ∧
      (∀ z q i, a q = A z → f.point i = E (b q) →
        r z q = pairTerm φ ψ (I ψ) η θ (I θ) (f.point i)
          ((P).symm q) ((P).symm z) (f.basis i)) := by
  classical
  let c := fun (i : Fin n) (w Z : topPt) =>
    pairTerm φ ψ (I ψ) η θ (I θ) (f.point i) w Z (f.basis i)
  let r := fun (z q : Y) => ∑ i, if f.point i = E (b q)
    then c i ((P).symm q) ((P).symm z) else 0
  have hzero (z q : Y) (h0 : ∀ i, f.point i ≠ E (b q)) : r z q = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (h0 i)
  have hf (i : Fin n) (w : topPt) : w ∈ Place.fiberAlong φ (I φ) (f.point i) ↔
      f.point i = E (b (P w)) := by
    rw [(h i).first_iff, (E).eq_symm_apply, eq_comm]
  have hmult (z q : Y) (hr : r z q ≠ 0) : localMultiplicity a q = 1 := by
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hzero z q) hr)
    have hw := (hf i ((P).symm q)).mpr (by rw [Equiv.apply_symm_apply]; exact not_not.mp hi)
    simpa only [Equiv.apply_symm_apply] using hu _ ((h i).first _ hw)
  refine ⟨r, ?_, fun z q _ => hzero z q, ?_⟩
  · intro z
    rw [sum_fiberMultiset_of_unramified_support a (A z) (r z) (hmult z)]
    simp only [pathPoles, Finsupp.finsetSum_apply, r]
    rw [Finset.sum_comm (s := (a.finite_fiber (A z)).toFinset)]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply sum_paths_at P _ (fun w => Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) w))
      _ (E ∘ b) _ z (c i) (hf i)
    intro w hw
    rw [(h i).second_iff w hw, Equiv.apply_symm_apply, Set.Finite.mem_toFinset]
    exact eq_comm
  · intro z q i _ hi
    change (∑ j, if f.point j = E (b q) then c j ((P).symm q) ((P).symm z) else 0) = _
    rw [Finset.sum_eq_single i, ite_eq_left hi]
    · exact fun j _ hj => ite_eq_right (fun hj' => hj (f.injective (hj'.trans hi.symm)))
    · simp

#print axioms exists_sheetSum

end
end Paper60.OggPort.Cauchy
