import Paper60.CMScanWork.MarkedIff
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Cusp.FiniteIndex

/-! # Descent of modularity along `X_Δ(N) → X_Δ'(N)` (Lemma 8.2, last step; Remark 9.2)

Let `Δ ≤ Δ'` with `-1 ∈ Δ`, and let `u`, `v` be automorphisms of the compact analytic curves
`X_Δ(N)` and `X_Δ'(N)` compatible with the natural map `F : X_Δ(N) → X_Δ'(N)`, that is
`F ∘ u = v ∘ F`.  Then `u` is modular iff `v` is modular.  No normality hypothesis is used.

The proof goes through the marked criterion of §5 (`Paper60.CMScanWork.MarkedIff.result`):
an automorphism is modular iff it maps cusps exactly to cusps and preserves the orders of point
stabilizers.

* `F` maps cusps to cusps and interior points to interior points, and it is surjective, so `u`
  preserves the cusps iff `v` does.
* For `z ∈ ℍ`, `|Stab_Γ'(z)| = |Stab_Γ(z)| · e(z)`, where `e(z)` is the local multiplicity of `F`
  at `[z]` (Tau Ceti: `card_stabilizer_mul_ellipticRamificationIndex` and
  `localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex`).
  Multiplicativity of local multiplicities applied to `F ∘ u = v ∘ F`, with `u` and `v`
  biholomorphisms (multiplicity one), gives `e(u x) = e(x)`.
-/

noncomputable section

open scoped MatrixGroups UpperHalfPlane Manifold
open MulAction TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient

namespace Paper60.ClaudeWork.DescentModular

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}

omit [NeZero N] in
theorem gammaDelta_mono (h : Δ ≤ Δ') : gammaDelta N Δ ≤ gammaDelta N Δ' :=
  Subgroup.map_mono (Subgroup.comap_mono h)

omit [NeZero N] in
theorem projectiveGroup_mono (h : Δ ≤ Δ') :
    Analytic.projectiveGroup (gammaDelta N Δ) ≤ Analytic.projectiveGroup (gammaDelta N Δ') :=
  Subgroup.map_mono (gammaDelta_mono h)

theorem isFiniteRelIndex (h : Δ ≤ Δ') :
    (Analytic.projectiveGroup (gammaDelta N Δ)).IsFiniteRelIndex
      (Analytic.projectiveGroup (gammaDelta N Δ')) := by
  refine ⟨fun h0 => ?_⟩
  have hR : (Analytic.projectiveGroup (gammaDelta N Δ)).relIndex
      psl2zToPSL2R.range ≠ 0 := by
    rw [Subgroup.relIndex_map_sl2zToPSL2R]
    exact Subgroup.FiniteIndex.index_ne_zero
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (projectiveGroup_mono h)
    (gammaDelta N Δ').map_sl2zToPSL2R_le_range_psl2zToPSL2R, h0, zero_mul] at hR
  exact hR rfl

/-- The natural map `X_Δ(N) → X_Δ'(N)` for `Δ ≤ Δ'`, as a finite holomorphic map of compact
analytic curves. -/
noncomputable def forget (h : Δ ≤ Δ') :
    FiniteHolomorphicMap (Analytic.Curve (gammaDelta N Δ)) (Analytic.Curve (gammaDelta N Δ')) :=
  letI := isFiniteRelIndex (N := N) h
  Fuchsian.compactifiedQuotientFiniteHolomorphicMap (projectiveGroup_mono h)

theorem forget_apply (h : Δ ≤ Δ') (x : Analytic.Curve (gammaDelta N Δ)) :
    forget h x = Subgroup.compactifiedQuotientMap (projectiveGroup_mono h) x := rfl

@[simp]
theorem forget_ofQuotient (h : Δ ≤ Δ') (z : ℍ) :
    forget h (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' z) := rfl

theorem forget_ofCusp (h : Δ ≤ Δ') (C : (Analytic.projectiveGroup (gammaDelta N Δ)).CuspOrbit) :
    forget h (.ofCusp C) = .ofCusp (Subgroup.cuspOrbitMap (projectiveGroup_mono h) C) := rfl

theorem forget_isCusp_iff (h : Δ ≤ Δ') (x : Analytic.Curve (gammaDelta N Δ)) :
    (∃ c, forget h x = .ofCusp c) ↔ (∃ c, x = .ofCusp c) := by
  cases x with
  | ofCusp C => exact ⟨fun _ => ⟨C, rfl⟩, fun _ => ⟨_, forget_ofCusp h C⟩⟩
  | ofQuotient p =>
    constructor
    · rintro ⟨c, hc⟩
      cases hc
    · rintro ⟨c, hc⟩
      cases hc

theorem forget_surjective (h : Δ ≤ Δ') : Function.Surjective (forget h) := by
  have := isFiniteRelIndex (N := N) h
  intro y
  cases y with
  | ofCusp C =>
    obtain ⟨D, rfl⟩ := Subgroup.cuspOrbitMap_surjective (projectiveGroup_mono h) C
    exact ⟨.ofCusp D, rfl⟩
  | ofQuotient p =>
    induction p using Quotient.inductionOn' with
    | h z => exact ⟨.ofQuotient (Quotient.mk'' z), rfl⟩

/-- `|Stab_Γ(z)| · e(z) = |Stab_Γ'(z)|`, with `e(z)` the local multiplicity of `forget` at `[z]`. -/
theorem card_stabilizer_mul_localMultiplicity (h : Δ ≤ Δ') (z : ℍ) :
    Nat.card (stabilizer (Analytic.projectiveGroup (gammaDelta N Δ)) z) *
        localMultiplicity (forget h) (.ofQuotient (Quotient.mk'' z)) =
      Nat.card (stabilizer (Analytic.projectiveGroup (gammaDelta N Δ')) z) := by
  rw [show ⇑(forget h) = Subgroup.compactifiedQuotientMap (projectiveGroup_mono h) from rfl,
    localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
  exact Subgroup.card_stabilizer_mul_ellipticRamificationIndex _ z

theorem aut_localMultiplicity {H : Subgroup SL(2, ℤ)} (u : Analytic.Aut H)
    (x : Analytic.Curve H) : localMultiplicity u x = 1 := by
  refine (localMultiplicity_eq_one_iff (.of_forall fun y =>
    (u.mdifferentiable (by simp)) y)).2 ⟨Set.univ, Filter.univ_mem, u.injective.injOn⟩

/-- Compatibility with biholomorphisms preserves the local multiplicity of `forget`. -/
theorem localMultiplicity_forget_apply (h : Δ ≤ Δ')
    (u : Analytic.Aut (gammaDelta N Δ)) (v : Analytic.Aut (gammaDelta N Δ'))
    (hv : ∀ x, forget h (u x) = v (forget h x)) (x : Analytic.Curve (gammaDelta N Δ)) :
    localMultiplicity (forget h) (u x) = localMultiplicity (forget h) x := by
  have hF : ∀ᶠ y in nhds x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (forget h) y :=
    .of_forall fun y => (forget h).holomorphic y
  have hcomp : (forget h ∘ u) = (v ∘ forget h) := funext hv
  have h1 := localMultiplicity_comp_of_eventually_mdifferentiableAt (x := x) (f := u)
    (g := forget h) (.of_forall fun y => (forget h).holomorphic y)
    (.of_forall fun y => (u.mdifferentiable (by simp)) y)
  have h2 := localMultiplicity_comp_of_eventually_mdifferentiableAt (x := x) (f := forget h)
    (g := v) (.of_forall fun y => (v.mdifferentiable (by simp)) y) hF
  rw [hcomp, h2, aut_localMultiplicity, aut_localMultiplicity] at h1
  simpa using h1.symm

/-- The cusp half of the marked criterion: `u` maps cusps exactly to cusps iff `v` does. -/
theorem preservesCusps_iff (h : Δ ≤ Δ')
    (u : Analytic.Aut (gammaDelta N Δ)) (v : Analytic.Aut (gammaDelta N Δ'))
    (hv : ∀ x, forget h (u x) = v (forget h x)) :
    (∀ P : Analytic.Curve (gammaDelta N Δ), (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) ↔
      (∀ Q : Analytic.Curve (gammaDelta N Δ'), (∃ c, v Q = .ofCusp c) ↔ (∃ c, Q = .ofCusp c)) := by
  have key : ∀ P, ((∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) ↔
      ((∃ c, v (forget h P) = .ofCusp c) ↔ (∃ c, forget h P = .ofCusp c)) := by
    intro P
    rw [← hv, forget_isCusp_iff, forget_isCusp_iff]
  constructor
  · intro hu Q
    obtain ⟨P, rfl⟩ := forget_surjective h Q
    exact (key P).mp (hu P)
  · intro hv' P
    exact (key P).mpr (hv' _)

theorem card_stabilizer_pos (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (z : ℍ) :
    0 < Nat.card (stabilizer Γ z) := Nat.card_pos

theorem card_stabilizer_eq_of_mk_eq (Γ : Subgroup PSL(2, ℝ)) {z w : ℍ}
    (hzw : (Quotient.mk'' z : orbitRel.Quotient Γ ℍ) = Quotient.mk'' w) :
    Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w) := by
  obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hzw)
  have hmem : (γ : PSL(2, ℝ)) ∈ Subgroup.normalizer (Γ : Set PSL(2, ℝ)) :=
    Subgroup.le_normalizer γ.2
  rw [← hγ]
  exact (CMScanWork.MarkedIff.card_stabilizer_smul hmem w).symm

/-- Shorthand for the order half of the marked criterion. -/
def PreservesOrders {H : Subgroup SL(2, ℤ)} (u : Analytic.Aut H) : Prop :=
  ∀ z w : ℍ, u (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w) →
    Nat.card (stabilizer (Analytic.projectiveGroup H) z) =
      Nat.card (stabilizer (Analytic.projectiveGroup H) w)

/-- If `v` preserves stabilizer orders on `X_Δ'(N)`, then so does any compatible `u`. -/
theorem preservesOrders_of_base (h : Δ ≤ Δ')
    (u : Analytic.Aut (gammaDelta N Δ)) (v : Analytic.Aut (gammaDelta N Δ'))
    (hv : ∀ x, forget h (u x) = v (forget h x)) (hvo : PreservesOrders v) :
    PreservesOrders u := by
  intro z w huzw
  have hv' : v (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w) := by
    rw [← forget_ofQuotient h z, ← hv, huzw, forget_ofQuotient]
  have h' := hvo z w hv'
  have he : localMultiplicity (forget h) (.ofQuotient (Quotient.mk'' w)) =
      localMultiplicity (forget h) (.ofQuotient (Quotient.mk'' z)) := by
    rw [← huzw, localMultiplicity_forget_apply h u v hv]
  have hz := card_stabilizer_mul_localMultiplicity h z
  have hw := card_stabilizer_mul_localMultiplicity h w
  rw [he] at hw
  have hpos : 0 < localMultiplicity (forget h) (.ofQuotient (Quotient.mk'' z)) := by
    have := card_stabilizer_pos (Analytic.projectiveGroup (gammaDelta N Δ')) z
    rw [← hz] at this
    exact Nat.pos_of_mul_pos_left this
  exact Nat.eq_of_mul_eq_mul_right hpos (hz.trans (h'.trans hw.symm))

/-- If `u` maps cusps exactly to cusps and preserves stabilizer orders on `X_Δ(N)`, then any
compatible `v` preserves stabilizer orders on `X_Δ'(N)`. -/
theorem preservesOrders_of_cover (h : Δ ≤ Δ')
    (u : Analytic.Aut (gammaDelta N Δ)) (v : Analytic.Aut (gammaDelta N Δ'))
    (hv : ∀ x, forget h (u x) = v (forget h x))
    (huc : ∀ P : Analytic.Curve (gammaDelta N Δ), (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c))
    (huo : PreservesOrders u) :
    PreservesOrders v := by
  intro z w hvzw
  set x : Analytic.Curve (gammaDelta N Δ) := .ofQuotient (Quotient.mk'' z) with hx
  -- `u x` is an interior point, say `[w₀]`.
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℍ, u x = .ofQuotient (Quotient.mk'' w₀) := by
    cases hux : u x with
    | ofCusp c =>
      obtain ⟨c', hc'⟩ := (huc x).mp ⟨c, hux⟩
      rw [hx] at hc'
      cases hc'
    | ofQuotient p =>
      induction p using Quotient.inductionOn' with
      | h w₀ => exact ⟨w₀, rfl⟩
  have hmk : (Quotient.mk'' w₀ : orbitRel.Quotient (Analytic.projectiveGroup (gammaDelta N Δ')) ℍ)
      = Quotient.mk'' w := by
    have h1 : forget h (u x) = .ofQuotient (Quotient.mk'' w) := by
      rw [hv, hx, forget_ofQuotient, hvzw]
    rw [hw₀, forget_ofQuotient] at h1
    injection h1
  have he : localMultiplicity (forget h) (.ofQuotient (Quotient.mk'' w₀)) =
      localMultiplicity (forget h) x := by
    rw [← hw₀, localMultiplicity_forget_apply h u v hv]
  have hz := card_stabilizer_mul_localMultiplicity h z
  have hw := card_stabilizer_mul_localMultiplicity h w₀
  rw [he, ← huo z w₀ hw₀, hz] at hw
  exact hw.trans (card_stabilizer_eq_of_mk_eq _ hmk)

/-- **Lemma 8.2 (last step) and Remark 9.2.** For automorphisms `u` of `X_Δ(N)` and `v` of
`X_Δ'(N)` compatible with the natural map, `u` is modular iff `v` is modular.  No normality
hypothesis on `Γ_Δ(N)` in `Γ_Δ'(N)` is needed. -/
theorem isModular_iff_of_descends
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) (h : Δ ≤ Δ')
    (u : Analytic.Aut (gammaDelta N Δ)) (v : Analytic.Aut (gammaDelta N Δ'))
    (hv : ∀ x, forget h (u x) = v (forget h x)) :
    Analytic.IsModular u ↔ Analytic.IsModular v := by
  rw [CMScanWork.MarkedIff.result N Δ hΔ u, CMScanWork.MarkedIff.result N Δ' (h hΔ) v]
  constructor
  · rintro ⟨huc, huo⟩
    exact ⟨(preservesCusps_iff h u v hv).mp huc,
      preservesOrders_of_cover h u v hv huc huo⟩
  · rintro ⟨hvc, hvo⟩
    exact ⟨(preservesCusps_iff h u v hv).mpr hvc, preservesOrders_of_base h u v hv hvo⟩

/-- **Lemma 8.2, last step.** If every automorphism of `X_Δ(N)` descends to `X_Δ'(N)` and all
automorphisms of `X_Δ'(N)` are modular, then all automorphisms of `X_Δ(N)` are modular. -/
theorem lemma_8_2_conclusion
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) (h : Δ ≤ Δ')
    (hdesc : ∀ u : Analytic.Aut (gammaDelta N Δ), ∃ v : Analytic.Aut (gammaDelta N Δ'),
      ∀ x, forget h (u x) = v (forget h x))
    (hmod : ∀ v : Analytic.Aut (gammaDelta N Δ'), Analytic.IsModular v) :
    ∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u := by
  intro u
  obtain ⟨v, hv⟩ := hdesc u
  exact (isModular_iff_of_descends hΔ h u v hv).mpr (hmod v)

end Paper60.ClaudeWork.DescentModular
