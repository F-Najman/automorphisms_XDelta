import CheckPositiveArea
import CheckPositiveAtlas
import CheckPositiveMetricSpec

/-! Change of variables between a pair of coordinate patches. -/

noncomputable section
namespace Paper60.OggPort.Cauchy

open Filter Set Topology MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {X Y : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- On one target patch, restrict the fibre to one source patch. The
function vanishes outside the image of the specified part of the target. -/
def patchSum (jX : X → ℂ → ℂ) (fib : X → Finset Y) (A : Y → ℝ)
    (x : X) (U : Set X) (V : Set Y) (z : ℂ) : ℝ :=
  if z ∈ (chartAt ℂ x) '' U then
    ∑ w ∈ (fib ((chartAt ℂ x).symm z)).filter (· ∈ V), A w * ‖jX x z‖ ^ 2
  else 0

omit [T2Space Y] [T2Space X] [CompactSpace X] in
theorem integrate_patch (b : Atlas Y) (jX : X → ℂ → ℂ) (jY : Y → ℂ → ℂ)
    (r : Y → X) (J : Y → ℂ) (fib : X → Finset Y)
    (hr : Continuous r) (hfib : ∀ x y, y ∈ fib x ↔ r y = x)
    (hjX : ∀ i, ∀ z ∈ (chartAt ℂ i).target, jX i z ≠ 0)
    (hjY : ∀ i, ∀ z ∈ (chartAt ℂ i).target, jY i z ≠ 0)
    (x : X) (y : Y) (hy : y ∈ b.idx) (U : Set X)
    (hm : MeasurableSet U)
    (hu : U ⊆ (chartAt ℂ x).source) (hn : ∀ w, r w ∈ U → J w ≠ 0)
    (hd : ∀ z ∈ (chartAt ℂ y).target, r ((chartAt ℂ y).symm z) ∈ (chartAt ℂ x).source →
      let w := (chartAt ℂ y).symm z
      HasDerivAt (fun s => chartAt ℂ x (r ((chartAt ℂ y).symm s)))
        (J w * jY y z / jX x (chartAt ℂ x (r w))) z)
    (G A : Y → ℝ) (hg : Good jY G) (he : ∀ w, r w ∈ U → G w = ‖J w‖ ^ 2 * A w) :
    Integrable (patchSum jX fib A x U (b.piece y)) ∧
      (∫ z, patchSum jX fib A x U (b.piece y) z) =
        ∫ t in ((chartAt ℂ y) '' (b.piece y ∩ r ⁻¹' U)), density jY G y t := by
  let c := chartAt ℂ x
  let e := chartAt ℂ y
  let s := e '' (b.piece y ∩ r ⁻¹' U)
  let f (t : ℂ) := c (r (e.symm t))
  let d (t : ℂ) := J (e.symm t) * jY y t / jX x (f t)
  let W (z : ℂ) := if z ∈ c '' U then
    (fib (c.symm z)).filter (· ∈ b.piece y) else ∅
  have hs : MeasurableSet s := b.measurable_coord_subset hy inter_subset_left
    ((b.measurable y hy).inter (hr.measurable hm))
  have hs' : s ⊆ b.coord y := image_mono inter_subset_left
  have ht (t : ℂ) (h : t ∈ s) :
      t ∈ e.target ∧ e.symm t ∈ b.piece y ∧ r (e.symm t) ∈ U := by
    obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := h
    have hw₀ := b.piece_sub hy hw
    rw [e.left_inv hw₀]
    exact ⟨e.map_source hw₀, hw, hw'⟩
  have hw (z : ℂ) (w : Y) (h : w ∈ W z) :
      w ∈ b.piece y ∧ r w ∈ U ∧ c (r w) = z := by
    unfold W at h
    split at h
    · next hz =>
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
      rw [c.left_inv (hu hv), hfib] at h₁
      rw [h₁]
      exact ⟨h₂, hv, rfl⟩
    · simp at h
  have eq : patchSum jX fib A x U (b.piece y) =
      fun z => ∑ w ∈ W z, A w * ‖jX x z‖ ^ 2 := by
    funext z
    unfold patchSum W c
    split <;> simp
  rw [eq]
  refine integral_finite_sheets W e (fun z w => A w * ‖jX x z‖ ^ 2) s f d _
    hs ((b.integrable hg hy).mono_set hs') ?_ ?_ ?_ ?_ ?_
  · intro z w h
    obtain ⟨h₁, h₂, h₃⟩ := hw z w h
    refine ⟨⟨w, ⟨h₁, h₂⟩, rfl⟩, ?_⟩
    unfold f
    rw [e.left_inv (b.piece_sub hy h₁), h₃]
  · intro t h
    obtain ⟨h₁, h₂, h₃⟩ := ht t h
    refine ⟨e.symm t, ⟨?_, e.right_inv h₁⟩, ?_⟩
    · unfold W f
      rw [ite_eq_left (mem_image_of_mem c h₃), c.left_inv (hu h₃)]
      exact Finset.mem_filter.mpr ⟨(hfib _ _).mpr rfl, h₂⟩
    · rintro w ⟨hw', rfl⟩
      exact (e.left_inv (b.piece_sub hy (hw _ _ hw').1)).symm
  · intro z w h
    obtain ⟨h₁, h₂, h₃⟩ := hw z w h
    have hh := hjX x _ (c.map_source (hu h₂))
    rw [h₃] at hh
    change G (e.symm (e w)) * ‖jY y (e w)‖ ^ 2 = _
    unfold d f
    rw [e.left_inv (b.piece_sub hy h₁), h₃, he w h₂, norm_div, norm_mul]
    have hn' := norm_ne_zero_iff.mpr hh
    field_simp
  · intro t h
    obtain ⟨h₁, _, h₃⟩ := ht t h
    have ha : AnalyticAt ℂ f t := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      have hc := hr.continuousAt.comp (e.continuousAt_symm h₁)
      filter_upwards [e.open_target.mem_nhds h₁, hc (c.open_source.mem_nhds (hu h₃))]
        with z hz hz'
      exact (hd z hz hz').differentiableAt
    have hd' : HasDerivAt f (d t) t := hd _ h₁ (hu h₃)
    exact hd'.deriv ▸ ha.hasStrictDerivAt
  · intro t h
    obtain ⟨h₁, _, h₃⟩ := ht t h
    exact div_ne_zero (mul_ne_zero (hn _ h₃) (hjY _ _ h₁))
      (hjX _ _ (c.map_source (hu h₃)))

#print axioms integrate_patch

end Paper60.OggPort.Cauchy
