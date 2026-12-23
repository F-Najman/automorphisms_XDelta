import Paper60.AutomorphismLiftingWork.CoveringLift
import Mathlib.Topology.Germ
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-! # Global lifts from local lifts through a Fuchsian orbit projection

Let `Γ ≤ PSL(2, ℝ)` be discrete and countable, and let `φ : ℍ → Γ \ ℍ` be a map.  A *local lift*
of `φ` on an open set `V` is a holomorphic map `f` with `π ∘ f = φ` on `V`, where `π` is the orbit
projection.  Elliptic points are allowed: `π` need not be a covering map.

* `exists_eqOn_smul_of_qmk_eq`: two holomorphic maps `f, g` on a connected open set with
  `π ∘ f = π ∘ g` differ by a single element of `Γ` (Baire category and the identity theorem).
* The germs of local lifts form an étale space `Etale Γ φ` over `ℍ`; by the previous point it is a
  covering space with fibre `Γ`, as soon as local lifts exist everywhere and `φ` is not constant on
  any nonempty open set (`isCoveringMap_proj`).
* Since `ℍ` is simply connected, the covering has a continuous section, and evaluating germs gives
  a global holomorphic lift (`exists_lift_of_local`).

This is the monodromy argument which replaces ordinary covering theory in the presence of elliptic
points, in the last lifting argument of §5 (Lemma 5.1, `lem:orbifold`, used for Theorem 5.6,
`thm:criterion`). -/

noncomputable section

namespace Paper60.OrbifoldLiftWork

open MulAction UpperHalfPlane Filter Topology Set
open Paper60.FreeLiftWork
open scoped MatrixGroups Manifold

variable {Γ : Subgroup PSL(2, ℝ)}

/-! ### Uniqueness of lifts up to `Γ` -/

theorem continuous_restrict_of_mdifferentiableAt {U : Set ℍ} {f : ℍ → ℍ}
    (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) : Continuous (fun z : U ↦ f z) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hf z z.2).continuousAt.comp continuous_subtypeVal.continuousAt

theorem mdifferentiableAt_smul_comp {f : ℍ → ℍ} {z : ℍ} (γ : Γ)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ γ • f w) z := by
  simp only [Subgroup.smul_def]
  exact (HalfPlaneAut.mdifferentiable_psl_smul (γ : PSL(2, ℝ)) (f z)).comp z hf

/-- The identity theorem for holomorphic maps into `ℍ`. -/
theorem eqOn_of_eventuallyEq {U : Set ℍ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f g : ℍ → ℍ} (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) {z₀ : ℍ} (hz₀ : z₀ ∈ U)
    (hfg : f =ᶠ[𝓝 z₀] g) : EqOn f g U := by
  set U' : Set ℂ := (↑) '' U with hU'def
  have hU'o : IsOpen U' := isOpenEmbedding_coe.isOpenMap U hU
  have hU'c : IsPreconnected U' := hUc.image _ continuous_coe.continuousOn
  have hd : ∀ {h : ℍ → ℍ}, (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h z) →
      AnalyticOnNhd ℂ (fun w : ℂ ↦ ((h (ofComplex w) : ℍ) : ℂ)) U' := by
    intro h hh
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU'o
    obtain ⟨z, hz, rfl⟩ := hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ ((h τ : ℍ) : ℂ)) z :=
      (mdifferentiable_coe (h z)).comp z (hh z hz)
    exact (mdifferentiableAt_iff.mp h1).differentiableWithinAt
  have heq : (fun w : ℂ ↦ ((f (ofComplex w) : ℍ) : ℂ)) =ᶠ[𝓝 (z₀ : ℂ)]
      fun w ↦ ((g (ofComplex w) : ℍ) : ℂ) := by
    have h1 : ∀ᶠ w in 𝓝 (z₀ : ℂ), f (ofComplex w) = g (ofComplex w) := by
      have hc : ContinuousAt (fun w : ℂ ↦ (ofComplex w : ℍ)) (z₀ : ℂ) :=
        (mdifferentiableAt_ofComplex z₀.im_pos).continuousAt
      have : ofComplex (z₀ : ℂ) = z₀ := ofComplex_apply z₀
      exact hc.eventually (this ▸ hfg)
    filter_upwards [h1] with w hw
    rw [hw]
  have := (hd hf).eqOn_of_preconnected_of_eventuallyEq (hd hg) hU'c ⟨z₀, hz₀, rfl⟩ heq
  intro z hz
  have h2 := this ⟨z, hz, rfl⟩
  simp only [ofComplex_apply] at h2
  exact UpperHalfPlane.ext h2

/-- **Holomorphic lifts are unique up to `Γ`.**  Two holomorphic maps on a connected open set
with the same image in `Γ \ ℍ` differ by one element of `Γ`. -/
theorem exists_eqOn_smul_of_qmk_eq [Countable Γ] {U : Set ℍ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hne : U.Nonempty) {f g : ℍ → ℍ}
    (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (hfg : ∀ z ∈ U, qmk Γ (f z) = qmk Γ (g z)) :
    ∃ γ : Γ, ∀ z ∈ U, f z = γ • g z := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : Nonempty U := hne.to_subtype
  set A : Γ → Set U := fun γ ↦ {z | f z = γ • g z} with hAdef
  have hA : ∀ γ, IsClosed (A γ) := fun γ ↦
    isClosed_eq (continuous_restrict_of_mdifferentiableAt hf)
      ((continuous_const_smul γ).comp (continuous_restrict_of_mdifferentiableAt hg))
  have hcov : ⋃ γ, A γ = univ := by
    refine eq_univ_of_forall fun z ↦ mem_iUnion.mpr ?_
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_qmk_eq (hfg z z.2)
    exact ⟨γ, hγ.symm⟩
  obtain ⟨γ, z₀, hz₀⟩ := nonempty_interior_of_iUnion_of_closed hA hcov
  have hO : IsOpen ((↑) '' interior (A γ) : Set ℍ) := hU.isOpenMap_subtypeVal _ isOpen_interior
  have hev : f =ᶠ[𝓝 (z₀ : ℍ)] fun z ↦ γ • g z := by
    filter_upwards [hO.mem_nhds ⟨z₀, hz₀, rfl⟩] with z hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact interior_subset hz'
  exact ⟨γ, eqOn_of_eventuallyEq hU hUc hf (fun z hz ↦ mdifferentiableAt_smul_comp γ (hg z hz))
    z₀.2 hev⟩

/-! ### The étale space of germs of local lifts -/

variable (Γ) (φ : ℍ → orbitRel.Quotient Γ ℍ)

/-- `f` is a holomorphic lift of `φ` on `V`. -/
def IsLiftOn (f : ℍ → ℍ) (V : Set ℍ) : Prop :=
  ∀ w ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f w ∧ qmk Γ (f w) = φ w

/-- Germs at `z` of local lifts of `φ`. -/
def LiftGerm (z : ℍ) : Set (Germ (𝓝 z) ℍ) :=
  {g | ∃ (f : ℍ → ℍ) (V : Set ℍ), IsOpen V ∧ z ∈ V ∧ IsLiftOn Γ φ f V ∧
    g = (f : Germ (𝓝 z) ℍ)}

/-- The étale space of germs of local lifts of `φ`. -/
def Etale : Type := Σ z : ℍ, LiftGerm Γ φ z

/-- The germs of a local lift `f` at the points of `V`. -/
def sheet (f : ℍ → ℍ) (V : Set ℍ) : Set (Etale Γ φ) :=
  {x | x.1 ∈ V ∧ (x.2 : Germ (𝓝 x.1) ℍ) = (f : Germ (𝓝 x.1) ℍ)}

instance : TopologicalSpace (Etale Γ φ) :=
  .generateFrom {S | ∃ f V, IsOpen V ∧ IsLiftOn Γ φ f V ∧ S = sheet Γ φ f V}

/-- The projection of the étale space to `ℍ`. -/
def proj : Etale Γ φ → ℍ := Sigma.fst

/-- The germ of a local lift at a point. -/
def mk {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) {z : ℍ} (hz : z ∈ V) (hf : IsLiftOn Γ φ f V) :
    Etale Γ φ :=
  ⟨z, ⟨f, f, V, hV, hz, hf, rfl⟩⟩

variable {Γ φ}

theorem IsLiftOn.mono {f : ℍ → ℍ} {V W : Set ℍ} (hf : IsLiftOn Γ φ f V) (h : W ⊆ V) :
    IsLiftOn Γ φ f W := fun w hw ↦ hf w (h hw)

theorem IsLiftOn.smul {f : ℍ → ℍ} {V : Set ℍ} (hf : IsLiftOn Γ φ f V) (γ : Γ) :
    IsLiftOn Γ φ (fun w ↦ γ • f w) V := fun w hw ↦
  ⟨mdifferentiableAt_smul_comp γ (hf w hw).1, by rw [qmk_smul]; exact (hf w hw).2⟩

theorem isOpen_sheet {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) (hf : IsLiftOn Γ φ f V) :
    IsOpen (sheet Γ φ f V) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, V, hV, hf, rfl⟩

theorem mk_mem_sheet {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) {z : ℍ} (hz : z ∈ V)
    (hf : IsLiftOn Γ φ f V) : mk Γ φ hV hz hf ∈ sheet Γ φ f V :=
  ⟨hz, rfl⟩

/-- The germs of a local lift form a continuous section over its domain. -/
theorem continuous_mk {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) (hf : IsLiftOn Γ φ f V) :
    Continuous (fun w : V ↦ mk Γ φ hV w.2 hf) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨g, W, hW, -, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨hwW, hwg⟩
  have hfg : f =ᶠ[𝓝 (w : ℍ)] g := Germ.coe_eq.mp hwg
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (hfg.eventually_nhds.and (hW.mem_nhds hwW))] with y hy
  exact ⟨hy.2, Germ.coe_eq.mpr hy.1⟩

/-- Two translates of one local lift with the same germ come from the same group element, as
`φ` is not constant on open sets. -/
theorem eq_of_germ_smul_eq
    (hnc : ∀ W : Set ℍ, IsOpen W → W.Nonempty → ∃ w₁ ∈ W, ∃ w₂ ∈ W, φ w₁ ≠ φ w₂)
    {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) (hf : IsLiftOn Γ φ f V) {z : ℍ} (hz : z ∈ V)
    {γ δ : Γ}
    (h : ((fun w ↦ γ • f w : ℍ → ℍ) : Germ (𝓝 z) ℍ) = ((fun w ↦ δ • f w : ℍ → ℍ))) :
    γ = δ := by
  have h' := Germ.coe_eq.mp h
  obtain ⟨t, ht, hto, hzt⟩ := eventually_nhds_iff.mp h'
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := hnc (t ∩ V) (hto.inter hV) ⟨z, hzt, hz⟩
  have hf12 : f w₁ ≠ f w₂ := fun heq ↦ hne (by
    rw [← (hf w₁ hw₁.2).2, ← (hf w₂ hw₂.2).2, heq])
  have hfix : ∀ w ∈ t, ((δ : PSL(2, ℝ))⁻¹ * γ) • f w = f w := fun w hw ↦ by
    have := ht w hw
    simp only [Subgroup.smul_def] at this
    rw [mul_smul, this, inv_smul_smul]
  have h1 := Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
    (hfix w₁ hw₁.1) (hfix w₂ hw₂.1) hf12.symm
  exact Subtype.ext (inv_mul_eq_one.mp h1).symm

variable [Countable Γ]

/-- Every germ of a local lift over the domain of `f` is the germ of a translate of `f`. -/
theorem mem_iUnion_sheet {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) (hf : IsLiftOn Γ φ f V)
    {x : Etale Γ φ} (hx : proj Γ φ x ∈ V) : x ∈ ⋃ γ : Γ, sheet Γ φ (fun w ↦ γ • f w) V := by
  obtain ⟨z, ⟨_, g, W, hW, hzW, hg, rfl⟩⟩ := x
  change z ∈ V at hx
  set C := connectedComponentIn (V ∩ W) z
  have hCo : IsOpen C := (hV.inter hW).connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn ⟨hx, hzW⟩
  have hCs : C ⊆ V ∩ W := connectedComponentIn_subset _ _
  obtain ⟨γ, hγ⟩ := exists_eqOn_smul_of_qmk_eq hCo isPreconnected_connectedComponentIn
    ⟨z, hzC⟩ (f := g) (g := f) (fun w hw ↦ (hg w (hCs hw).2).1)
    (fun w hw ↦ (hf w (hCs hw).1).1)
    (fun w hw ↦ by rw [(hg w (hCs hw).2).2, (hf w (hCs hw).1).2])
  refine mem_iUnion.mpr ⟨γ, hx, Germ.coe_eq.mpr ?_⟩
  filter_upwards [hCo.mem_nhds hzC] with w hw
  exact hγ w hw

variable [DiscreteTopology Γ]

/-- The local trivialization of the étale space over the domain of a local lift. -/
def triv (hnc : ∀ W : Set ℍ, IsOpen W → W.Nonempty → ∃ w₁ ∈ W, ∃ w₂ ∈ W, φ w₁ ≠ φ w₂)
    {f : ℍ → ℍ} {V : Set ℍ} (hV : IsOpen V) (hf : IsLiftOn Γ φ f V)
    [Nonempty (ℍ → Etale Γ φ)] : Bundle.Trivialization Γ (proj Γ φ) :=
  IsOpen.trivializationDiscrete (f := proj Γ φ)
    (fun γ : Γ ↦ sheet Γ φ (fun w ↦ γ • f w) V) V hV
    (fun γ W hWV ↦ by
      constructor
      · intro hW
        have : proj Γ φ ⁻¹' W ∩ sheet Γ φ (fun w ↦ γ • f w) V =
            sheet Γ φ (fun w ↦ γ • f w) W := by
          ext x
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hWV h1, h3⟩⟩
        rw [this]
        exact isOpen_sheet hW ((hf.smul γ).mono hWV)
      · intro hO
        have hc := continuous_mk hV (hf.smul γ)
        have : W = (↑) '' ((fun w : V ↦ mk Γ φ hV w.2 (hf.smul γ)) ⁻¹'
            (proj Γ φ ⁻¹' W ∩ sheet Γ φ (fun w ↦ γ • f w) V)) := by
          ext w
          constructor
          · intro hw
            exact ⟨⟨w, hWV hw⟩, ⟨hw, mk_mem_sheet hV (hWV hw) (hf.smul γ)⟩, rfl⟩
          · rintro ⟨w', ⟨hw', -⟩, rfl⟩
            exact hw'
        rw [this]
        exact hV.isOpenMap_subtypeVal _ (hO.preimage hc))
    (fun γ ↦ by
      rintro ⟨z, g⟩ ⟨-, hg⟩ ⟨z', g'⟩ ⟨-, hg'⟩ hzz'
      change z = z' at hzz'
      subst hzz'
      exact congrArg (Sigma.mk z) (Subtype.ext (hg.trans hg'.symm)))
    (fun γ w hw ↦ ⟨mk Γ φ hV hw (hf.smul γ), mk_mem_sheet hV hw (hf.smul γ), rfl⟩)
    (fun γ δ hγδ ↦ by
      refine Set.disjoint_left.mpr fun x hx hx' ↦ hγδ ?_
      exact eq_of_germ_smul_eq hnc hV hf hx.1 (hx.2.symm.trans hx'.2))
    (fun x hx ↦ mem_iUnion_sheet hV hf hx)

/-- **The étale space of germs of local lifts is a covering space of `ℍ`.** -/
theorem isCoveringMap_proj
    (hloc : ∀ z, ∃ (f : ℍ → ℍ) (V : Set ℍ), IsOpen V ∧ z ∈ V ∧ IsLiftOn Γ φ f V)
    (hnc : ∀ W : Set ℍ, IsOpen W → W.Nonempty → ∃ w₁ ∈ W, ∃ w₂ ∈ W, φ w₁ ≠ φ w₂) :
    IsCoveringMap (proj Γ φ) := by
  intro z
  obtain ⟨f, V, hV, hzV, hf⟩ := hloc z
  have : Nonempty (ℍ → Etale Γ φ) := ⟨fun _ ↦ mk Γ φ hV hzV hf⟩
  exact (IsEvenlyCovered.of_trivialization (t := triv hnc hV hf) hzV).to_isEvenlyCovered_preimage

/-- **Local lifts everywhere give a global holomorphic lift.** -/
theorem exists_lift_of_local
    (hloc : ∀ z, ∃ (f : ℍ → ℍ) (V : Set ℍ), IsOpen V ∧ z ∈ V ∧ IsLiftOn Γ φ f V)
    (hnc : ∀ W : Set ℍ, IsOpen W → W.Nonempty → ∃ w₁ ∈ W, ∃ w₂ ∈ W, φ w₁ ≠ φ w₂) :
    ∃ F : ℍ → ℍ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ z, qmk Γ (F z) = φ z := by
  have cov := isCoveringMap_proj hloc hnc
  obtain ⟨f₀, V₀, hV₀, hIV₀, hf₀⟩ := hloc UpperHalfPlane.I
  obtain ⟨s, ⟨-, hs⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id ℍ)
    UpperHalfPlane.I (mk Γ φ hV₀ hIV₀ hf₀) rfl
  have hs' : ∀ z, (s z).1 = z := fun z ↦ congrFun hs z
  set F : ℍ → ℍ := fun z ↦ Germ.value (s z).2.1 with hFdef
  have key : ∀ z₀, ∃ (h : ℍ → ℍ), IsLiftOn Γ φ h {z₀} ∧ F =ᶠ[𝓝 z₀] h := by
    intro z₀
    obtain ⟨f, V, hV, hzV, hf⟩ := hloc z₀
    have hx : proj Γ φ (s z₀) ∈ V := by
      change (s z₀).1 ∈ V
      rw [hs']
      exact hzV
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp (mem_iUnion_sheet hV hf hx)
    refine ⟨fun w ↦ γ • f w, (hf.smul γ).mono (singleton_subset_iff.mpr hzV), ?_⟩
    filter_upwards [s.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_sheet hV (hf.smul γ)).mem_nhds hγ)] with z hz
    obtain ⟨-, hz2⟩ := hz
    simp only [hFdef]
    rw [hz2, Germ.value_ofFun, hs']
  refine ⟨F, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨h, hh, hFh⟩ := key z
    exact (hh z rfl).1.congr_of_eventuallyEq hFh
  · obtain ⟨h, hh, hFh⟩ := key z
    rw [hFh.self_of_nhds]
    exact (hh z rfl).2

end Paper60.OrbifoldLiftWork
