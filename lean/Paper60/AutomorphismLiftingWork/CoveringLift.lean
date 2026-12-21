import Paper60.AutomorphismLiftingWork.HalfPlaneAut
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Lifting cusp-preserving automorphisms through a free Fuchsian quotient

Let `Γ ≤ PSL(2, ℝ)` be discrete and act freely on `ℍ`.  Then the orbit projection
`π : ℍ → Γ \ ℍ` is a covering map, and `ℍ` is simply connected, so every continuous self-map of
`Γ \ ℍ` lifts through `π`.  If `u` is a biholomorphism of the compactified quotient `X(Γ)` which
maps cusps to cusps and non-cusps to non-cusps, then `u` restricts to the open quotient `Γ \ ℍ`,
and lifting `u` and `u⁻¹` gives holomorphic maps `F, G : ℍ → ℍ` with `G ∘ F` and `F ∘ G` deck
transformations, i.e. elements of `Γ`.  Hence `F` is an automorphism of `ℍ`, so `F = (g • ·)`
with `g ∈ PSL(2, ℝ)` (`Paper60.HalfPlaneAut.exists_eq_smul_of_leftInverse`), and `g` normalizes
`Γ` because `F` maps `Γ`-orbits to `Γ`-orbits.

This is the torsion-free case of the last argument in the proof of Lemma 5.1 (`lem:orbifold`)
of the manuscript, which is the last step of Theorem 5.6 (`thm:criterion`). -/

noncomputable section

namespace Paper60.FreeLiftWork

open MulAction Subgroup.CompactifiedQuotient UpperHalfPlane
open scoped MatrixGroups Manifold ContDiff

/-! ### Topology of the upper half-plane -/

instance contractibleSpace_upperHalfPlane : ContractibleSpace ℍ := by
  have hc : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt Complex.imLm.isLinear 0
  have : ContractibleSpace {z : ℂ | 0 < z.im} :=
    hc.contractibleSpace ⟨Complex.I, by simp⟩
  let e : ℍ ≃ₜ {z : ℂ | 0 < z.im} :=
    { toFun := fun τ ↦ ⟨(τ : ℂ), τ.im_pos⟩
      invFun := fun z ↦ ⟨z, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := UpperHalfPlane.continuous_coe.subtype_mk _
      continuous_invFun := Continuous.upperHalfPlaneMk continuous_subtypeVal _ }
  exact e.contractibleSpace

instance simplyConnectedSpace_upperHalfPlane : SimplyConnectedSpace ℍ :=
  SimplyConnectedSpace.ofContractible ℍ

instance locallyPathConnectedSpace_upperHalfPlane : LocallyPathConnectedSpace ℍ :=
  ChartedSpace.locallyPathConnectedSpace ℂ ℍ

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

/-- The orbit projection `ℍ → Γ \ ℍ`. -/
abbrev qmk (Γ : Subgroup PSL(2, ℝ)) : ℍ → orbitRel.Quotient Γ ℍ := Quotient.mk (orbitRel Γ ℍ)

omit [DiscreteTopology Γ] in
theorem qmk_smul (γ : Γ) (τ : ℍ) : qmk Γ (γ • τ) = qmk Γ τ :=
  Quotient.sound (orbitRel_apply.mpr (mem_orbit τ γ))

omit [DiscreteTopology Γ] in
theorem exists_smul_eq_of_qmk_eq {τ τ' : ℍ} (h : qmk Γ τ = qmk Γ τ') : ∃ γ : Γ, γ • τ' = τ :=
  mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))

/-! ### The covering map -/

/-- **For a free action the orbit projection is a covering map.** -/
theorem isCoveringMap_qmk (hfree : ∀ z : ℍ, stabilizer Γ z = ⊥) : IsCoveringMap (qmk Γ) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  have h := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  have hs : Quotient.mk (orbitRel Γ ℍ) '' {e : ℍ | stabilizer Γ e = ⊥} = Set.univ := by
    simp only [hfree, Set.ofPred_true, Set.image_univ]
    exact Set.range_eq_univ.mpr Quotient.mk_surjective
  rwa [hs] at h

/-- **Every continuous self-map of the free quotient lifts to `ℍ`.** -/
theorem exists_lift (hfree : ∀ z : ℍ, stabilizer Γ z = ⊥) {φ : orbitRel.Quotient Γ ℍ →
    orbitRel.Quotient Γ ℍ} (hφ : Continuous φ) :
    ∃ F : ℍ → ℍ, Continuous F ∧ ∀ τ, qmk Γ (F τ) = φ (qmk Γ τ) := by
  set f : C(ℍ, orbitRel.Quotient Γ ℍ) := ⟨φ ∘ qmk Γ, hφ.comp continuous_quotient_mk'⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMap_qmk hfree).existsUnique_continuousMap_lifts f
    UpperHalfPlane.I (φ (qmk Γ UpperHalfPlane.I)).out (Quotient.out_eq _)
  exact ⟨F, F.continuous, fun τ ↦ congrFun hF τ⟩

/-- **Deck transformations are elements of `Γ`.** -/
theorem exists_eq_smul_of_qmk_comp_eq (hfree : ∀ z : ℍ, stabilizer Γ z = ⊥) {F : ℍ → ℍ}
    (hF : Continuous F) (hπ : ∀ τ, qmk Γ (F τ) = qmk Γ τ) : ∃ γ : Γ, ∀ τ, F τ = γ • τ := by
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_qmk_eq (hπ UpperHalfPlane.I)
  refine ⟨γ, fun τ ↦ congrFun ((isCoveringMap_qmk hfree).eq_of_comp_eq hF
    (continuous_const_smul γ) (funext fun τ ↦ ?_) UpperHalfPlane.I hγ.symm) τ⟩
  simp only [Function.comp_apply, hπ, qmk_smul]

/-! ### Holomorphy of lifts -/

/-- **A continuous lift of a holomorphic map is holomorphic**: near a point, the lift is the
composite of the map with a holomorphic local section of the orbit projection. -/
theorem mdifferentiable_of_lift (hfree : ∀ z : ℍ, stabilizer Γ z = ⊥) {F : ℍ → ℍ}
    (hF : Continuous F) {φ : ℍ → orbitRel.Quotient Γ ℍ}
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hFφ : ∀ τ, qmk Γ (F τ) = φ τ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
  intro τ₀
  obtain ⟨e, he, hpe⟩ := (isCoveringMap_qmk hfree).isLocalHomeomorph (F τ₀)
  -- `e.symm` is a local section of the orbit projection, holomorphic at `qmk (F τ₀)`.
  have hsec : (e.symm ∘ qmk Γ) =ᶠ[nhds (F τ₀)] id := by
    filter_upwards [e.open_source.mem_nhds he] with τ hτ
    simp only [Function.comp_apply, id, hpe, e.left_inv hτ]
  have hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm (qmk Γ (F τ₀)) :=
    Subgroup.mdifferentiableAt_of_comp_quotientMk (hfree (F τ₀))
      (mdifferentiableAt_id.congr_of_eventuallyEq hsec)
  have hloc : F =ᶠ[nhds τ₀] e.symm ∘ φ := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)] with τ hτ
    simp only [Function.comp_apply, ← hFφ, hpe, e.left_inv hτ]
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e.symm ∘ φ) τ₀ :=
    hs.comp_of_eq τ₀ (hφ τ₀) (hFφ τ₀).symm
  exact hcomp.congr_of_eventuallyEq hloc

/-- A map into the open quotient is holomorphic as soon as its composite with the inclusion into
the compactified quotient is. -/
theorem mdifferentiableAt_of_ofQuotient_comp {g : ℍ → orbitRel.Quotient Γ ℍ} {x : ℍ}
    (hc : ContinuousAt g x)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ (ofQuotient (g τ) : Γ.CompactifiedQuotient)) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
  rw [mdifferentiableAt_iff_target] at h ⊢
  refine ⟨hc, ?_⟩
  have heq : (extChartAt 𝓘(ℂ) (ofQuotient (g x) : Γ.CompactifiedQuotient) ∘
      fun τ ↦ (ofQuotient (g τ) : Γ.CompactifiedQuotient)) = extChartAt 𝓘(ℂ) (g x) ∘ g := by
    funext τ
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      chartAt_ofQuotient, ofQuotientChart_ofQuotient]
  rw [← heq]
  exact h.2

/-! ### The normalizer -/

/-- If a lift `F = (g • ·)` maps `Γ`-orbits to `Γ`-orbits, then `g Γ g⁻¹ ⊆ Γ`. -/
theorem conj_mem_of_lift (hfree : ∀ z : ℍ, stabilizer Γ z = ⊥) {F : ℍ → ℍ}
    (hF : ∀ γ : Γ, ∀ τ, qmk Γ (F (γ • τ)) = qmk Γ (F τ)) {g : PSL(2, ℝ)}
    (hg : ∀ τ, F τ = g • τ) {h : PSL(2, ℝ)} (hh : h ∈ Γ) : g * h * g⁻¹ ∈ Γ := by
  obtain ⟨δ, hδ⟩ := exists_eq_smul_of_qmk_comp_eq hfree (F := fun τ ↦ (g * h * g⁻¹) • τ)
    (continuous_const_smul _) (fun τ ↦ by
      have h1 : (g * h * g⁻¹) • τ = F ((⟨h, hh⟩ : Γ) • (g⁻¹ • τ)) := by
        rw [hg, Subgroup.mk_smul, mul_smul, mul_smul]
      rw [h1, hF, hg, smul_inv_smul])
  have : g * h * g⁻¹ = (δ : PSL(2, ℝ)) := FaithfulSMul.eq_of_smul_eq_smul fun τ ↦ by
    rw [hδ τ, Subgroup.smul_def]
  rw [this]
  exact δ.property

/-! ### Cusp-preserving automorphisms -/

/-- The point of the open quotient underlying a non-cuspidal point (junk at the cusps). -/
def toQuot (Γ : Subgroup PSL(2, ℝ)) : Γ.CompactifiedQuotient → orbitRel.Quotient Γ ℍ
  | .ofQuotient p => p
  | .ofCusp _ => qmk Γ UpperHalfPlane.I

omit [DiscreteTopology Γ] in
theorem ofQuotient_toQuot {x : Γ.CompactifiedQuotient} (hx : ¬ ∃ c, x = ofCusp c) :
    ofQuotient (toQuot Γ x) = x := by
  cases x with
  | ofQuotient p => rfl
  | ofCusp c => exact absurd ⟨c, rfl⟩ hx

/-- A cusp-preserving biholomorphism of `X(Γ)`, restricted to the open quotient. -/
def restrictQuot (u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient) :
    orbitRel.Quotient Γ ℍ → orbitRel.Quotient Γ ℍ :=
  fun p ↦ toQuot Γ (u (ofQuotient p))

theorem ofQuotient_restrictQuot
    {u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient}
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c)) (p : orbitRel.Quotient Γ ℍ) :
    ofQuotient (restrictQuot u p) = u (ofQuotient p) := by
  refine ofQuotient_toQuot fun hc ↦ ?_
  obtain ⟨c, hc⟩ := (hu _).mp hc
  cases hc

theorem preserves_cusps_symm
    {u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient}
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c)) (P : Γ.CompactifiedQuotient) :
    (∃ c, u.symm P = ofCusp c) ↔ (∃ c, P = ofCusp c) := by
  have h := hu (u.symm P)
  rw [u.apply_symm_apply] at h
  exact h.symm

theorem continuous_restrictQuot
    {u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient}
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c)) :
    Continuous (restrictQuot u) := by
  rw [isOpenEmbedding_ofQuotient.continuous_iff]
  have : (ofQuotient ∘ restrictQuot u) = u ∘ ofQuotient :=
    funext (ofQuotient_restrictQuot hu)
  rw [this]
  exact u.continuous.comp continuous_ofQuotient

theorem mdifferentiable_restrictQuot_comp
    {u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient}
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (restrictQuot u ∘ qmk Γ) := by
  intro τ
  refine mdifferentiableAt_of_ofQuotient_comp
    ((continuous_restrictQuot hu).comp continuous_quotient_mk').continuousAt ?_
  have heq : (fun τ ↦ (ofQuotient ((restrictQuot u ∘ qmk Γ) τ) : Γ.CompactifiedQuotient)) =
      u ∘ ofQuotient ∘ qmk Γ :=
    funext fun τ ↦ ofQuotient_restrictQuot hu _
  rw [heq]
  exact ((u.mdifferentiable (by simp)).comp (mdifferentiable_ofQuotient.comp
    (Subgroup.mdifferentiable_quotientMk Γ))) τ

/-- **The torsion-free lifting argument.**  Let `Γ ≤ PSL(2, ℝ)` be discrete and act freely on
`ℍ`.  Every biholomorphism of `X(Γ)` mapping cusps to cusps and non-cusps to non-cusps is induced
by an element of the normalizer of `Γ` in `PSL(2, ℝ)`. -/
theorem exists_normalizer_of_preserves_cusps (hfree : ∀ z : ℍ, stabilizer Γ z = ⊥)
    (u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient)
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c)) :
    ∃ g : Subgroup.normalizer (Γ : Set PSL(2, ℝ)), ∀ z : ℍ,
      u (ofQuotient (qmk Γ z)) = ofQuotient (qmk Γ ((g : PSL(2, ℝ)) • z)) := by
  have hu' := preserves_cusps_symm hu
  -- Lift `u` and `u⁻¹` through the covering map.
  obtain ⟨F, hFc, hF⟩ := exists_lift hfree (continuous_restrictQuot hu)
  obtain ⟨G, hGc, hG⟩ := exists_lift hfree (continuous_restrictQuot hu')
  have hFh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F :=
    mdifferentiable_of_lift hfree hFc (mdifferentiable_restrictQuot_comp hu) hF
  have hGh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G :=
    mdifferentiable_of_lift hfree hGc (mdifferentiable_restrictQuot_comp hu') hG
  -- The two restrictions are mutually inverse.
  have hvu : ∀ p, restrictQuot u.symm (restrictQuot u p) = p := fun p ↦
    ofQuotient_injective (by
      rw [ofQuotient_restrictQuot hu', ofQuotient_restrictQuot hu, u.symm_apply_apply])
  have huv : ∀ p, restrictQuot u (restrictQuot u.symm p) = p := fun p ↦
    ofQuotient_injective (by
      rw [ofQuotient_restrictQuot hu, ofQuotient_restrictQuot hu', u.apply_symm_apply])
  -- `G ∘ F` and `F ∘ G` are deck transformations.
  obtain ⟨γ₀, hγ₀⟩ := exists_eq_smul_of_qmk_comp_eq hfree (hGc.comp hFc) fun τ ↦ by
    simp only [Function.comp_apply, hG, hF, hvu]
  obtain ⟨γ₁, hγ₁⟩ := exists_eq_smul_of_qmk_comp_eq hfree (hFc.comp hGc) fun τ ↦ by
    simp only [Function.comp_apply, hG, hF, huv]
  -- Hence `F` and `G` are automorphisms of `ℍ`, i.e. Möbius transformations.
  obtain ⟨g, hg⟩ := HalfPlaneAut.exists_eq_smul_of_leftInverse hFh
    ((HalfPlaneAut.mdifferentiable_psl_smul ((γ₀⁻¹ : Γ) : PSL(2, ℝ))).comp hGh)
    (fun τ ↦ by
      change γ₀⁻¹ • (G ∘ F) τ = τ
      rw [hγ₀ τ, inv_smul_smul])
  obtain ⟨g', hg'⟩ := HalfPlaneAut.exists_eq_smul_of_leftInverse hGh
    ((HalfPlaneAut.mdifferentiable_psl_smul ((γ₁⁻¹ : Γ) : PSL(2, ℝ))).comp hFh)
    (fun τ ↦ by
      change γ₁⁻¹ • (F ∘ G) τ = τ
      rw [hγ₁ τ, inv_smul_smul])
  set gP : PSL(2, ℝ) := (g : PSL(2, ℝ)) with hgPdef
  set g'P : PSL(2, ℝ) := (g' : PSL(2, ℝ)) with hg'Pdef
  have hgP : ∀ τ, F τ = gP • τ := fun τ ↦ by rw [hg τ, hgPdef, UpperHalfPlane.pslMk_smul]
  have hg'P : ∀ τ, G τ = g'P • τ := fun τ ↦ by rw [hg' τ, hg'Pdef, UpperHalfPlane.pslMk_smul]
  -- Both lifts map `Γ`-orbits to `Γ`-orbits.
  have hForb : ∀ γ : Γ, ∀ τ, qmk Γ (F (γ • τ)) = qmk Γ (F τ) := fun γ τ ↦ by
    rw [hF, hF, qmk_smul]
  have hGorb : ∀ γ : Γ, ∀ τ, qmk Γ (G (γ • τ)) = qmk Γ (G τ) := fun γ τ ↦ by
    rw [hG, hG, qmk_smul]
  have hrel : gP = g'P⁻¹ * (γ₀ : PSL(2, ℝ)) := by
    rw [eq_inv_mul_iff_mul_eq]
    exact FaithfulSMul.eq_of_smul_eq_smul (α := ℍ) fun τ ↦ by
      rw [mul_smul, ← hgP, ← hg'P]
      exact hγ₀ τ
  refine ⟨⟨gP, fun n ↦ ⟨fun hn ↦ conj_mem_of_lift hfree hForb hgP hn, fun hn ↦ ?_⟩⟩, fun z ↦ ?_⟩
  · have hk := conj_mem_of_lift hfree hGorb hg'P hn
    have hn' : n = (γ₀ : PSL(2, ℝ))⁻¹ * (g'P * (gP * n * gP⁻¹) * g'P⁻¹) * γ₀ := by
      rw [hrel]
      group
    rw [hn']
    exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem γ₀.property) hk) γ₀.property
  · rw [← ofQuotient_restrictQuot hu, ← hF z, hgP z]

end Paper60.FreeLiftWork
