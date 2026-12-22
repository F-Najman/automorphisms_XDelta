import CMPeriods

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison
open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve
open scoped TensorProduct Classical
noncomputable section

/-! Present a period image by a complex vector space of the asserted dimension
and a discrete subgroup spanning that space over the reals. -/
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

abbrev Std (d : ℕ) := Fin d → ℂ

/-- Discreteness of the lattice pulled back to a space of complex coordinates. -/
theorem discrete_preimage (L : Submodule ℤ V)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ L)
    (hli : LinearIndependent ℝ fun i => (b i : V))
    (hsp : Submodule.span ℝ (Set.range fun i => (b i : V)) = ⊤)
    {d : ℕ} (j : Std d →ₗ[ℂ] V) (hj : Function.Injective j) :
    DiscreteTopology (L.comap (j.restrictScalars ℤ)) := by
  let bR := Module.Basis.mk hli hsp.ge
  let g := bR.equivFun.toLinearMap.comp (j.restrictScalars ℝ)
  let Z := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
  have hb (i : Fin n) : bR.equivFun (b i : V) = (Pi.basisFun ℝ (Fin n)) i := by
    rw [← show bR i = (b i : V) by simp [bR]]
    simp
    ext k
    by_cases h : k = i <;> simp [h]
  have he (x : L) : bR.equivFun (x : V) ∈ Z := by
    let l := (bR.equivFun.toLinearMap.restrictScalars ℤ).comp L.subtype
    have hh : Submodule.span ℤ (Set.range b) ≤ Z.comap l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change bR.equivFun (b i : V) ∈ Z
      rw [hb]
      exact Submodule.subset_span (Set.mem_range_self _)
    apply hh
    rw [b.span_eq]
    exact Submodule.mem_top
  have hg : Set.MapsTo g (L.comap (j.restrictScalars ℤ)) Z :=
    fun x hx => he ⟨j x, hx⟩
  have hinj : Function.Injective g := bR.equivFun.injective.comp hj
  let : DiscreteTopology (Z : Set (Fin n → ℝ)) := ZSpan.discreteTopology_pi_basisFun
  exact DiscreteTopology.of_continuous_injective
    (g.continuous_of_finiteDimensional.restrict hg) (Subtype.map_injective _ hinj)

/-- The image of the original periods spans the entire image vector space. -/
theorem full_preimage (L : Submodule ℤ V)
    (hsp : Submodule.span ℝ (L : Set V) = ⊤)
    (U : Module.End ℂ V) (hs : ∀ x ∈ L, U x ∈ L)
    {d : ℕ} (e : LinearMap.range U ≃ₗ[ℂ] Std d) :
    Submodule.span ℝ ((L.comap (((LinearMap.range U).subtype.comp
      e.symm.toLinearMap).restrictScalars ℤ)) : Set (Std d)) = ⊤ := by
  let q := (e.toLinearMap.comp U.rangeRestrict).restrictScalars ℝ
  have hq : Function.Surjective q := e.surjective.comp (LinearMap.range_eq_top.mp U.range_rangeRestrict)
  have ht : Submodule.span ℝ (q '' (L : Set V)) = ⊤ := by
    rw [← Submodule.map_span, hsp, Submodule.map_top, LinearMap.range_eq_top.mpr hq]
  apply top_unique
  rw [← ht]
  apply Submodule.span_mono
  rintro _ ⟨x, hx, rfl⟩
  change (e.symm (e (U.rangeRestrict x)) : LinearMap.range U).val ∈ L
  rw [e.symm_apply_apply]
  exact hs x hx

/-- The subtorus is the image of the linear operator modulo periods. -/
def torusImage (L : Submodule ℤ V) (U : Module.End ℂ V) : Submodule ℤ (V ⧸ L) :=
  LinearMap.range (L.mkQ.comp (U.restrictScalars ℤ))

/-- The quotient map gives coordinates for the image, including a full discrete kernel. -/
def HasPeriodImage (L : Submodule ℤ V) (U : Module.End ℂ V) (d : ℕ) : Prop :=
  ∃ (j : Std d →ₗ[ℂ] V), Function.Injective j ∧ LinearMap.range j = LinearMap.range U ∧
    DiscreteTopology (L.comap (j.restrictScalars ℤ)) ∧
    Submodule.span ℝ ((L.comap (j.restrictScalars ℤ)) : Set (Std d)) = ⊤ ∧
    ∃ e : (Std d ⧸ L.comap (j.restrictScalars ℤ)) ≃ₗ[ℤ] torusImage L U,
      ∀ z, (e (Submodule.Quotient.mk z)).val = L.mkQ (j z)

theorem present_image (L : Submodule ℤ V)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ L)
    (hli : LinearIndependent ℝ fun i => (b i : V))
    (hsp : Submodule.span ℝ (Set.range fun i => (b i : V)) = ⊤)
    (U : Module.End ℂ V) [FiniteDimensional ℂ V] (hs : ∀ x ∈ L, U x ∈ L)
    {d : ℕ} (hd : Module.finrank ℂ (LinearMap.range U) = d) : HasPeriodImage L U d := by
  let e := (Module.finBasisOfFinrankEq ℂ _ hd).equivFun
  let j := (LinearMap.range U).subtype.comp e.symm.toLinearMap
  have hj : Function.Injective j := (LinearMap.range U).injective_subtype.comp e.symm.injective
  have hr : LinearMap.range j = LinearMap.range U := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e.symm z).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hspan : Submodule.span ℝ (L : Set V) = ⊤ := by
    apply top_unique
    rw [← hsp]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact (b i).property)
  refine ⟨j, hj, hr, discrete_preimage L b hli hsp j hj, full_preimage L hspan U hs e, ?_⟩
  let φ := L.mkQ.comp (j.restrictScalars ℤ)
  have he : LinearMap.range φ = torusImage L U := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ : j z ∈ LinearMap.range U := by rw [← hr]; exact LinearMap.mem_range_self j z
      exact ⟨x, congrArg L.mkQ hx⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ : U x ∈ LinearMap.range j := by rw [hr]; exact LinearMap.mem_range_self U _
      exact ⟨z, congrArg L.mkQ hz⟩
  have hk : LinearMap.ker φ = L.comap (j.restrictScalars ℤ) := by
    unfold φ
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  let e' := (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ he))
  refine ⟨e', ?_⟩
  intro z
  rfl

/-- The descended integral operator on the complex period torus. -/
def descended (L : Submodule ℤ V) (U : Module.End ℂ V)
    (hs : ∀ z ∈ L, U z ∈ L) : Module.End ℤ (V ⧸ L) :=
  L.mapQ L (U.restrictScalars ℤ) (fun _ hx => hs _ hx)

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
theorem descended_mk (L : Submodule ℤ V) (U : Module.End ℂ V)
    (hs : ∀ z ∈ L, U z ∈ L) (x : V) :
    descended L U hs (L.mkQ x) = L.mkQ (U x) := rfl

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
theorem descended_range (L : Submodule ℤ V) (U : Module.End ℂ V)
    (hs : ∀ z ∈ L, U z ∈ L) :
    LinearMap.range (descended L U hs) = torusImage L U := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨L.mkQ v, rfl⟩

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
theorem descended_identity (L : Submodule ℤ V) (U : Module.End ℂ V)
    (hs : ∀ z ∈ L, U z ∈ L) {m : ℤ} (h : U * U = m • U) :
    descended L U hs * descended L U hs = m • descended L U hs := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := L.mkQ_surjective x
  change L.mkQ ((U * U) z) = m • L.mkQ (U z)
  rw [h, LinearMap.smul_apply, map_zsmul]

section Application
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {Q : PolynomialAt N} {u : AddMonoid.End (JH N Δ)} {m : ℤ} {p : ℕ} [Fact p.Prime]

open P2MW.S_ModularCurve_exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf.CHAJRed in
theorem SelectsCM.period_image (hs : SelectsCM Δ p m Q) (hp : ¬ p ∣ N)
    (hu : Evaluates Δ Q u) :
    HasPeriodImage (periods Δ) (coverAction Δ Q)
      (Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ)) := by
  obtain ⟨n, b, hi, hsp⟩ :=
    exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH N Δ) (isCongruenceSubgroup_gammaH N Δ)
  obtain ⟨ι, hι⟩ := exists_marking Δ
  let := finiteDimensional_intermediateCuspForms N Δ
  exact present_image (periods Δ) b hi hsp (coverAction Δ Q) (hι.stable hu) (hs.cover_rank hp hu)

#print axioms SelectsCM.period_image
end Application

end
end Paper60.CMComparison
