import Mathlib
import Paper60.Level63Genus
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Topology.Algebra.Projectivization

/-! # The intrinsic canonical linear system of the exceptional level-63 curve -/

namespace Paper60.Level63.CanonicalDifferentials

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open scoped Manifold LinearAlgebra.Projectivization

noncomputable section

abbrev X := Analytic.Curve (gammaDelta 63 delta63)

local instance : CompactSpace X :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType X :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The differentials here are global holomorphic covector fields on the compactified quotient. -/
theorem finrank_holomorphic : Module.finrank ℂ (holomorphicOneForms X) = 9 :=
  finrank_holomorphicOneForms_eq_genus.trans gammaDelta63_genus

/-- At each point of the actual compact curve, some holomorphic differential is nonzero. -/
theorem exists_form_nonvanishing (x : X) : ∃ ω : holomorphicOneForms X, ω.val x ≠ 0 := by
  classical
  by_contra! h
  let D := WeilDivisor.ofPoint x
  have section_at (ω : holomorphicOneForms X) (y : X) : IsDifferentialSectionAt (-D) ω.val y := by
    have hh := mem_holomorphicOneForms.mp ω.property y
    by_cases he : y = x
    · subst y
      have hp : (-D) x = -1 := by
        change -(D x) = -1
        rw [show D x = 1 from WeilDivisor.coeff_ofPoint_self _]
      refine ⟨hh.meromorphicAt, ?_, fun _ ↦ hh, fun _ ↦ h ω⟩
      rw [hp, neg_neg]
      have hne : ω.val.order x ≠ 0 := fun h0 ↦ hh.order_eq_zero_iff.mp h0 (h ω)
      have hn := hh.order_nonneg
      rcases eq_or_ne (ω.val.order x) ⊤ with ht | ht
      · simp [ht]
      lift ω.val.order x to ℤ using ht with n
      norm_cast at *
      omega
    · apply isDifferentialSectionAt_iff_of_eq_zero _ |>.mpr hh
      change -(D y) = 0
      rw [show D y = 0 from WeilDivisor.coeff_ofPoint_of_ne he, neg_zero]
  let incl : holomorphicOneForms X →ₗ[ℂ] differentialSections (-D) ⊤ :=
    { toFun := fun ω ↦ ⟨_, restrict_mem_differentialSections fun y _ ↦ section_at ω y⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective incl := by
    intro ω η heq
    apply Subtype.ext
    funext y
    exact congrArg (fun s : differentialSections (-D) ⊤ ↦ s.val ⟨y, trivial⟩) heq
  have : Module.Finite ℂ (differentialSections (-D) ⊤) :=
    Module.Finite.equiv (differentialSheafSectionsEquiv (-D) ⊤)
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_holomorphic, finrank_differentialSections_neg] at hr
  have hrr := finrank_divisorSheaf_euler_characteristic D
  rw [show WeilDivisor.degree D = 1 from WeilDivisor.degree_ofPoint _,
    analyticGenus_eq_genus, show genus X = 9 from gammaDelta63_genus] at hrr
  have hdim : 1 < Module.finrank ℂ (divisorSections D ⊤) := by
    change 1 < Module.finrank ℂ ((divisorSheaf D).obj.obj (Opposite.op ⊤))
    omega
  obtain ⟨F, hF⟩ := exists_finiteHolomorphicMap_degree_eq_one_of_one_lt_finrank_divisorSections_ofPoint hdim
  have hg := F.genus_eq_genus_iff.mpr (Or.inl hF)
  rw [show genus X = 9 from gammaDelta63_genus, genus_onePoint_complex] at hg
  contradiction

/-- A basis of the complete space of holomorphic differentials. -/
def basis : Module.Basis (Fin 9) ℂ (holomorphicOneForms X) :=
  let _ := Module.Free.of_divisionRing ℂ (holomorphicOneForms X)
  let _ : FiniteDimensional ℂ (holomorphicOneForms X) := finiteDimensional_holomorphicOneForms
  Module.finBasisOfFinrankEq ℂ _ finrank_holomorphic

private def evalInChart (e : OpenPartialHomeomorph X ℂ) (x : X) :
    Module.Dual ℂ (holomorphicOneForms X) where
  toFun ω := ω.val.coeff e (e x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordinates (e : OpenPartialHomeomorph X ℂ) (x : X) : Fin 9 → ℂ :=
  basis.dualBasis.equivFun (evalInChart e x)

private theorem coordinates_apply (e : OpenPartialHomeomorph X ℂ) (x : X) (i : Fin 9) :
    coordinates e x i = (basis i).val.coeff e (e x) :=
  basis.dualBasis_equivFun _ _

private theorem coordinates_ne_zero (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ e.source) :
    coordinates e x ≠ 0 := by
  intro h
  obtain ⟨ω, hω⟩ := exists_form_nonvanishing x
  have hl : evalInChart e x = 0 := basis.dualBasis.equivFun.injective
    (h.trans (map_zero basis.dualBasis.equivFun).symm)
  have hc : ω.val.coeff e (e x) = 0 := DFunLike.congr_fun hl ω
  exact hω (by simpa using ((ω.val.coeff_eq_iff he hx).mp hc).symm)

/-- The canonical map of the compactified modular curve in homogeneous coordinates
given by a basis of its nine holomorphic differentials. -/
def canonicalMap (x : X) : ℙ ℂ (Fin 9 → ℂ) :=
  Projectivization.mk ℂ (coordinates (chartAt ℂ x) x)
    (coordinates_ne_zero _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x))

private theorem canonicalMap_eq_inChart (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ e.source) :
    canonicalMap x = Projectivization.mk ℂ (coordinates e x) (coordinates_ne_zero e he hx) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨deriv (e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x), ?_⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul, coordinates_apply, coordinates_apply, mul_comm]
  exact ((basis i).val.coeff_eq_coeff_mul_deriv he (IsManifold.chart_mem_maximalAtlas x)
    hx (mem_chart_source ℂ x)).symm

theorem continuous_canonicalMap : Continuous canonicalMap := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt ℂ x
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have hcont : Continuous fun y : e.source ↦ coordinates e y.val := by
    apply continuous_pi
    intro i
    simp only [coordinates_apply]
    rw [continuous_iff_continuousAt]
    intro y
    have hh := mem_holomorphicOneForms.mp (basis i).property y.val
    change ContinuousAt ((basis i).val.coeff e ∘ fun p : e.source ↦ e p.val) y
    apply ContinuousAt.comp (f := fun p : e.source ↦ e p.val)
      ((OneForm.holomorphicAt_iff_of_mem_maximalAtlas he y.property).mp hh).continuousAt
    exact (e.continuousAt y.property).comp (f := fun p : e.source ↦ p.val)
      continuous_subtypeVal.continuousAt
  have h := Projectivization.continuous_mk (K := ℂ) hcont
    (fun y : e.source ↦ coordinates_ne_zero e he y.property)
  have heq : ContinuousOn canonicalMap e.source := continuousOn_iff_continuous_domRestrict.mpr
    (h.congr fun y ↦ (canonicalMap_eq_inChart e he y.property).symm)
  exact heq.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ x))

theorem canonicalImage_connected : IsConnected (Set.range canonicalMap) :=
  isConnected_range continuous_canonicalMap

/-- No projective hyperplane contains the canonical image. -/
theorem canonicalImage_spans :
    Projectivization.Subspace.span (Set.range canonicalMap) = ⊤ := by
  let S := Projectivization.Subspace.span (Set.range canonicalMap)
  let U := S.submodule.comap basis.dualBasis.equivFun.toLinearMap
  have hU (x : X) : evalInChart (chartAt ℂ x) x ∈ U :=
    (Projectivization.Subspace.mem_submodule_iff S
      (coordinates_ne_zero _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x))).mpr
        (Projectivization.Subspace.subset_span _ (Set.mem_range_self x))
  have han : U.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro ω hω
    apply Subtype.ext
    funext x
    have h := (Submodule.mem_dualCoannihilator ω).mp hω _ (hU x)
    have hv := (ω.val.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).mp h
    simpa using hv.symm
  have htop : U = ⊤ := by
    have : FiniteDimensional ℂ (holomorphicOneForms X) := finiteDimensional_holomorphicOneForms
    have : FiniteDimensional ℂ (Module.Dual ℂ (holomorphicOneForms X)) :=
      FiniteDimensional.of_injective basis.dualBasis.equivFun.toLinearMap basis.dualBasis.equivFun.injective
    have : FiniteDimensional ℂ U := FiniteDimensional.of_injective U.subtype Subtype.val_injective
    exact (Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℂ)
      (V := holomorphicOneForms X) (W := U)).symm.trans (by rw [han, Submodule.dualAnnihilator_bot])
  have hS : S.submodule = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨l, rfl⟩ := basis.dualBasis.equivFun.surjective v
    exact show l ∈ U from htop ▸ Submodule.mem_top
  exact Projectivization.Subspace.submodule.injective
    (hS.trans Projectivization.Subspace.submodule.map_top.symm)

end
end Paper60.Level63.CanonicalDifferentials
