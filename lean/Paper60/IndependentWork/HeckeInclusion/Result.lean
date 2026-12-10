import Mathlib
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
import TauCeti.NumberTheory.ModularForms.Petersson.Normal
import TauCeti.NumberTheory.ModularForms.SturmBound
import Paper60.Congruence

/-! # Stage HeckeInclusion (parent G01)

For `105 ∣ N`, `11 ∤ N` and any `Δ ≤ (ℤ/N)ˣ`, the pull-back `S₂(Γ₀(105)) → S₂(Γ_Δ(N))` is
injective and `T₁₁`-equivariant. Moreover `re tr(T₁₁² | S₂(Γ₀(105))) ≤ S₁₁`, where
`S₁₁ = tr(⟨11⟩⁻¹ T₁₁² | S₂(Γ_Δ(N)))` is real (`result`). Everything is proved generically for
`M ∣ N`, `Γ₁(N) ≤ H ≤ Γ₀(N)` and a prime `p ∤ N` (`pullback_hecke`, `trace_le_sumSq`).
Operators on `S₂(H)` are the restrictions of Tau Ceti's `heckeTCuspNat`/`diamondOpCusp` on
`S₂(Γ₁(N))`. Level compatibility is Tau Ceti's `heckeTCuspNat_levelRaise` at `d = 1`.
Monotonicity uses the Petersson adjoint `peterssonInnerCosets_heckeTCuspNat_right` and an
orthogonal-complement trace splitting. Finite dimensionality follows from the Sturm bound.
`S11_gt_of_trace` derives `S₁₁ > 144` from the source trace `148`. -/

namespace Paper60.IndependentWork.HeckeInclusion

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-! ### Intermediate groups `Γ₁(N) ≤ H ≤ Γ₀(N)` -/

/-- Weight-two cusp forms for `Γ₁(N)`. -/
abbrev S1 (N : ℕ) := CuspForm ((Gamma1 N).map (mapGL ℝ)) 2
/-- Weight-two cusp forms for a subgroup `H ≤ SL₂(ℤ)`. -/
abbrev SH (H : Subgroup SL(2, ℤ)) := CuspForm (H.map (mapGL ℝ)) 2

variable {N : ℕ} [NeZero N] {H : Subgroup SL(2, ℤ)}

/-- Restriction `S₂(H) → S₂(Γ₁(N))` (identity on functions). -/
def resH (h1 : Gamma1 N ≤ H) : SH H →ₗ[ℂ] S1 N where
  toFun := CuspForm.restrict (Subgroup.map_mono h1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero N] in
theorem coe_resH (h1 : Gamma1 N ≤ H) (f : SH H) : ⇑(resH h1 f) = ⇑f := rfl

omit [NeZero N] in
theorem resH_injective (h1 : Gamma1 N ≤ H) : Function.Injective (resH h1) :=
  CuspForm.restrict_injective (Subgroup.map_mono h1)

/-- A `Γ₁(N)` cusp form comes from `H` iff it is fixed by the diamond operators of `H`. -/
theorem mem_range_resH_iff (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (f : S1 N) :
    f ∈ LinearMap.range (resH h1) ↔
      ∀ b : Gamma0 N, (b : SL(2, ℤ)) ∈ H →
        diamondOpCusp 2 ((Gamma0Map N).toHomUnits b) f = f := by
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le h1
  constructor
  · rintro ⟨g, rfl⟩ b hb
    have he := g.slash_action_eq' (mapGL ℝ (b : SL(2, ℤ))) (Subgroup.mem_map_of_mem _ hb)
    apply DFunLike.coe_injective
    rw [coe_diamondOpCusp 2 _ b rfl]
    exact he
  · intro h
    let g : SH H := {
      toFun := f
      holo' := f.holo'
      slash_action_eq' := fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hu
        have he := congrArg (fun z : S1 N ↦ (z : ℍ → ℂ)) (h ⟨a, h0 ha⟩ ha)
        change ⇑(diamondOpCusp 2 ((Gamma0Map N).toHomUnits ⟨a, h0 ha⟩) f) = ⇑f at he
        rw [coe_diamondOpCusp 2 _ ⟨a, h0 ha⟩ rfl] at he
        exact he
      zero_at_cusps' := fun {c} hc ↦ f.zero_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)) }
    exact ⟨g, rfl⟩

/-- Tau Ceti's `Tₚ` on `S₂(Γ₁(N))` preserves the forms coming from `H`. -/
theorem hecke_mem_range (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (p : ℕ) [NeZero p]
    (f : S1 N) (hf : f ∈ LinearMap.range (resH h1)) :
    heckeTCuspNat 2 p f ∈ LinearMap.range (resH h1) := by
  apply (mem_range_resH_iff h1 h0 _).mpr
  intro b hb
  have hfix := (mem_range_resH_iff h1 h0 f).mp hf b hb
  have hc : heckeTCuspNat 2 p (diamondOpCusp 2 ((Gamma0Map N).toHomUnits b) f) =
      diamondOpCusp 2 ((Gamma0Map N).toHomUnits b) (heckeTCuspNat 2 p f) :=
    LinearMap.congr_fun
      (commute_heckeTCuspNat_diamondOpCusp 2 p ((Gamma0Map N).toHomUnits b)).eq f
  rw [hfix] at hc
  exact hc.symm

/-- Every diamond operator preserves the forms coming from `H` (diamonds commute). -/
theorem diamond_mem_range (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (d : (ZMod N)ˣ)
    (f : S1 N) (hf : f ∈ LinearMap.range (resH h1)) :
    diamondOpCusp 2 d f ∈ LinearMap.range (resH h1) := by
  apply (mem_range_resH_iff h1 h0 _).mpr
  intro b hb
  have hfix := (mem_range_resH_iff h1 h0 f).mp hf b hb
  have h := LinearMap.congr_fun (diamondOpCusp_mul 2 ((Gamma0Map N).toHomUnits b) d) f
  rw [mul_comm, diamondOpCusp_mul, LinearMap.comp_apply, LinearMap.comp_apply, hfix] at h
  exact h.symm

/-- `S₂(H)` as the subspace of `S₂(Γ₁(N))`. -/
def rangeEquiv (h1 : Gamma1 N ≤ H) : SH H ≃ₗ[ℂ] LinearMap.range (resH h1) :=
  LinearEquiv.ofInjective (resH h1) (resH_injective h1)

/-- The operator induced on `S₂(H)` by an operator on `S₂(Γ₁(N))` preserving its image. -/
def opH (h1 : Gamma1 N ≤ H) (E : Module.End ℂ (S1 N))
    (hE : ∀ f ∈ LinearMap.range (resH h1), E f ∈ LinearMap.range (resH h1)) :
    Module.End ℂ (SH H) :=
  (rangeEquiv h1).symm.toLinearMap.comp ((E.restrict hE).comp (rangeEquiv h1).toLinearMap)

theorem resH_opH (h1 : Gamma1 N ≤ H) (E : Module.End ℂ (S1 N))
    (hE : ∀ f ∈ LinearMap.range (resH h1), E f ∈ LinearMap.range (resH h1)) (f : SH H) :
    resH h1 (opH h1 E hE f) = E (resH h1 f) :=
  congrArg Subtype.val ((rangeEquiv h1).apply_symm_apply ((E.restrict hE) (rangeEquiv h1 f)))

/-- **The Hecke operator `Tₚ` on `S₂(H)`**: the restriction of Tau Ceti's `heckeTCuspNat 2 p`
on `S₂(Γ₁(N))` to the image of `S₂(H)`. -/
def heckeH (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (p : ℕ) [NeZero p] : Module.End ℂ (SH H) :=
  opH h1 (heckeTCuspNat 2 p) (hecke_mem_range h1 h0 p)

/-- **The diamond operator `⟨d⟩` on `S₂(H)`**, restricted from `S₂(Γ₁(N))`. -/
def diamondH (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (d : (ZMod N)ˣ) : Module.End ℂ (SH H) :=
  opH h1 (diamondOpCusp 2 d) (diamond_mem_range h1 h0 d)

theorem resH_heckeH (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (p : ℕ) [NeZero p] (f : SH H) :
    resH h1 (heckeH h1 h0 p f) = heckeTCuspNat 2 p (resH h1 f) :=
  resH_opH h1 _ _ f

theorem resH_diamondH (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (d : (ZMod N)ˣ) (f : SH H) :
    resH h1 (diamondH h1 h0 d f) = diamondOpCusp 2 d (resH h1 f) :=
  resH_opH h1 _ _ f

/-- **The operator `⟨p⟩⁻¹ Tₚ²` on `S₂(H)`**, whose trace is the paper's `S_p` (§4). -/
def sumSqOp (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (p : ℕ) [NeZero p] (hpN : p.Coprime N) :
    Module.End ℂ (SH H) :=
  diamondH h1 h0 (ZMod.unitOfCoprime p hpN)⁻¹ * heckeH h1 h0 p * heckeH h1 h0 p

/-! ### Pull-back from `Γ₀(M)` for `M ∣ N` and compatibility with `Tₚ`, `p ∤ N` -/

omit [NeZero N] in
theorem gamma0_le_of_dvd {M : ℕ} (hMN : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro g hg
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
  exact (Int.natCast_dvd_natCast.mpr hMN).trans hg

/-- Pull-back (restriction) `S₂(Γ₀(M)) → S₂(H)` for `H ≤ Γ₀(M)`; identity on functions. -/
def pullback {M : ℕ} (hH : H ≤ Gamma0 M) : SH (Gamma0 M) →ₗ[ℂ] SH H where
  toFun := CuspForm.restrict (Subgroup.map_mono hH)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero N] in
theorem coe_pullback {M : ℕ} (hH : H ≤ Gamma0 M) (f : SH (Gamma0 M)) :
    ⇑(pullback hH f) = ⇑f := rfl

omit [NeZero N] in
/-- **The pull-back is injective.** -/
theorem pullback_injective {M : ℕ} (hH : H ≤ Gamma0 M) : Function.Injective (pullback hH) :=
  CuspForm.restrict_injective (Subgroup.map_mono hH)

/-- The actual `Tₚ` on `S₂(Γ₀(M))` (trivial character), restricted from `S₂(Γ₁(M))`. -/
abbrev heckeGamma0 (M : ℕ) [NeZero M] (p : ℕ) [NeZero p] : Module.End ℂ (SH (Gamma0 M)) :=
  heckeH (Gamma1_le_Gamma0 M) le_rfl p

/-- **Hecke compatibility of the pull-back.** For `M ∣ N`, `Γ₁(N) ≤ H ≤ Γ₀(N)` and a prime
`p ∤ N`, pulling back `S₂(Γ₀(M)) → S₂(H)` intertwines `Tₚ` at level `M` with `Tₚ` at level `N`. -/
theorem pullback_hecke {M : ℕ} [NeZero M] (hMN : M ∣ N) (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hpN : p.Coprime N) (f : SH (Gamma0 M)) :
    pullback (h0.trans (gamma0_le_of_dvd hMN)) (heckeGamma0 M p f) =
      heckeH h1 h0 p (pullback (h0.trans (gamma0_le_of_dvd hMN)) f) := by
  have hdvd : 1 * M ∣ N := by simpa using hMN
  have hV : ∀ (g : S1 M) (F : S1 N), ⇑F = ⇑g →
      CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g = F :=
    fun g F h ↦ _root_.CuspForm.ext fun τ ↦ by
      rw [CuspForm.levelRaise_one_apply]; exact (congrFun h τ).symm
  apply resH_injective h1
  rw [resH_heckeH]
  have key := heckeTCuspNat_levelRaise 2 hdvd hp hpN (resH (Gamma1_le_Gamma0 M) f)
  rw [hV (resH (Gamma1_le_Gamma0 M) f) (resH h1 (pullback _ f)) rfl,
    ← resH_heckeH (Gamma1_le_Gamma0 M) le_rfl p f,
    hV _ (resH h1 (pullback _ (heckeGamma0 M p f))) rfl] at key
  exact key.symm

/-- Diamond operators at level `N` fix the pull-back of a form for `Γ₀(M)`, `M ∣ N`. -/
theorem diamondH_pullback {M : ℕ} (hMN : M ∣ N) (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N)
    (d : (ZMod N)ˣ) (f : SH (Gamma0 M)) :
    diamondH h1 h0 d (pullback (h0.trans (gamma0_le_of_dvd hMN)) f) =
      pullback (h0.trans (gamma0_le_of_dvd hMN)) f := by
  apply resH_injective h1
  rw [resH_diamondH]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d b hb]
  exact f.slash_action_eq' _ (Subgroup.mem_map_of_mem _ (gamma0_le_of_dvd hMN b.2))

/-! ### Finite dimensionality (from Tau Ceti's Sturm bound) -/

omit [NeZero N] in
theorem finiteDimensional_SH [H.FiniteIndex] : FiniteDimensional ℂ (SH H) :=
  FiniteDimensional.of_injective
    ((ModularForm.sturmCoeffsₗ (𝒢 := H.map (mapGL ℝ)) 2).comp CuspForm.toModularFormₗ)
    (ModularForm.sturmCoeffsₗ_injective.comp CuspForm.toModularFormₗ_injective)

/-! ### Abstract trace monotonicity for `T† T` -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open scoped InnerProductSpace

/-- In a finite-dimensional inner product space, `tr(T† T)` is a nonnegative real. -/
theorem trace_adj_mul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T T' : Module.End ℂ E) (hadj : ∀ x y, ⟪T' x, y⟫_ℂ = ⟪x, T y⟫_ℂ) :
    0 ≤ (LinearMap.trace ℂ E (T' * T)).re ∧ (LinearMap.trace ℂ E (T' * T)).im = 0 := by
  let b := stdOrthonormalBasis ℂ E
  have he : ∀ i, ⟪b i, (T' * T) (b i)⟫_ℂ = ⟪T (b i), T (b i)⟫_ℂ := fun i ↦ by
    rw [Module.End.mul_apply, ← inner_conj_symm, hadj, inner_conj_symm]
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [he, Complex.re_sum, Complex.im_sum]
  refine ⟨Finset.sum_nonneg fun i _ ↦ inner_self_nonneg (𝕜 := ℂ),
    Finset.sum_eq_zero fun i _ ↦ ?_⟩
  exact inner_self_im (𝕜 := ℂ) _

/-- **Trace monotonicity.** Let `c` be a positive-definite Hermitian form on a finite-dimensional
complex space `V`, `T'` the `c`-adjoint of `T`, and `W` a subspace stable under `T` and `T'`.
Then `re tr(T' T | W) ≤ re tr(T' T | V)`; moreover `tr(T' T | V)` is real. -/
theorem trace_restrict_le [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V)
    (T T' : Module.End ℂ V) (hadj : ∀ x y, c.inner (T' x) y = c.inner x (T y))
    (W : Submodule ℂ V) (hT : ∀ w ∈ W, T w ∈ W) (hT' : ∀ w ∈ W, T' w ∈ W) :
    (LinearMap.trace ℂ W ((T' * T).restrict (fun w hw ↦ hT' _ (hT w hw)))).re ≤
        (LinearMap.trace ℂ V (T' * T)).re ∧
      (LinearMap.trace ℂ V (T' * T)).im = 0 := by
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have hadj' : ∀ x y, ⟪T' x, y⟫_ℂ = ⟪x, T y⟫_ℂ := hadj
  refine ⟨?_, (trace_adj_mul_self T T' hadj').2⟩
  -- `Wᗮ` is stable under `T` and `T'`
  have hTo : ∀ x ∈ Wᗮ, T x ∈ Wᗮ := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← hadj']
    exact hx _ (hT' u hu)
  have hT'o : ∀ x ∈ Wᗮ, T' x ∈ Wᗮ := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← inner_conj_symm, hadj', ← inner_conj_symm, hx _ (hT u hu)]
    simp
  have hWo : ∀ x ∈ Wᗮ, (T' * T) x ∈ Wᗮ := fun x hx ↦ hT'o _ (hTo x hx)
  -- split the trace along `V = W ⊕ Wᗮ`
  let Nb : Bool → Submodule ℂ V := fun i ↦ if i then W else Wᗮ
  have hint : DirectSum.IsInternal Nb :=
    (DirectSum.isInternal_submodule_iff_isCompl Nb (i := true) (j := false) (by decide)
      (by ext i; cases i <;> simp)).mpr W.isCompl_orthogonal
  have hmaps : ∀ i, Set.MapsTo (T' * T) (Nb i) (Nb i) := fun i ↦ by
    cases i
    · exact fun x hx ↦ hWo x hx
    · exact fun x hx ↦ hT' _ (hT x hx)
  rw [LinearMap.trace_eq_sum_trace_restrict hint hmaps, Fintype.sum_bool, Complex.add_re]
  -- the `Wᗮ` contribution is `tr(T'|Wᗮ ∘ T|Wᗮ) ≥ 0`
  have hres : ((T' * T).restrict (hmaps false)) =
      (T'.restrict hT'o) * (T.restrict hTo) := by
    ext x; rfl
  have hadjo : ∀ x y : Wᗮ, ⟪T'.restrict hT'o x, y⟫_ℂ = ⟪x, T.restrict hTo y⟫_ℂ :=
    fun x y ↦ hadj' x y
  have h0 := (trace_adj_mul_self (T.restrict hTo) (T'.restrict hT'o) hadjo).1
  rw [hres] at *
  have : (LinearMap.trace ℂ (Nb true) ((T' * T).restrict (hmaps true))) =
      LinearMap.trace ℂ W ((T' * T).restrict (fun w hw ↦ hT' _ (hT w hw))) := rfl
  rw [this]
  change _ ≤ _ + (LinearMap.trace ℂ (Wᗮ) ((T'.restrict hT'o) * (T.restrict hTo))).re
  linarith

end Abstract

/-! ### The Petersson product on `S₂(H)` and monotonicity of `S_p` -/

/-- The `Γ₁(N)` Petersson product pulled back to `S₂(H)` along the injective restriction (a
positive multiple of the Petersson product of `H`; only positivity and adjointness are used). -/
@[instance_reducible]
def peterssonCoreH (h1 : Gamma1 N ≤ H) : InnerProductSpace.Core ℂ (SH H) where
  inner f g := _root_.CuspForm.peterssonInnerCosets (resH h1 f) (resH h1 g)
  conj_inner_symm f g := _root_.CuspForm.peterssonInnerCosets_conj_symm _ _
  re_inner_nonneg f := _root_.CuspForm.peterssonInnerCosets_self_re_nonneg _
  add_left f g h := by
    simp only [map_add]; exact _root_.CuspForm.peterssonInnerCosets_add_left _ _ _
  smul_left f g c := by
    simp only [map_smul]; exact _root_.CuspForm.peterssonInnerCosets_smul_left c _ _
  definite f h := resH_injective h1 (by
    rw [map_zero]; exact _root_.CuspForm.peterssonInnerCosets_definite _ h)

/-- **Petersson adjoint of `Tₚ` on `S₂(H)`** (`p ∤ N`): `⟪⟨p⟩⁻¹ Tₚ x, y⟫ = ⟪x, Tₚ y⟫`. -/
theorem peterssonCoreH_adj (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) {p : ℕ} [NeZero p]
    (hpN : p.Coprime N) (x y : SH H) :
    (peterssonCoreH h1).inner
        ((diamondH h1 h0 (ZMod.unitOfCoprime p hpN)⁻¹ * heckeH h1 h0 p) x) y =
      (peterssonCoreH h1).inner x (heckeH h1 h0 p y) := by
  change _root_.CuspForm.peterssonInnerCosets
      (resH h1 (diamondH h1 h0 (ZMod.unitOfCoprime p hpN)⁻¹ (heckeH h1 h0 p x))) (resH h1 y) =
    _root_.CuspForm.peterssonInnerCosets (resH h1 x) (resH h1 (heckeH h1 h0 p y))
  rw [resH_diamondH, resH_heckeH, resH_heckeH]
  exact (peterssonInnerCosets_heckeTCuspNat_right 2 hpN (resH h1 x) (resH h1 y)).symm

/-- `⟨p⟩⁻¹ Tₚ²` on a pull-back from `Γ₀(M)` is the pull-back of `Tₚ²`. -/
theorem sumSqOp_pullback {M : ℕ} [NeZero M] (hMN : M ∣ N) (h1 : Gamma1 N ≤ H)
    (h0 : H ≤ Gamma0 N) {p : ℕ} [NeZero p] (hp : p.Prime) (hpN : p.Coprime N)
    (f : SH (Gamma0 M)) :
    sumSqOp h1 h0 p hpN (pullback (h0.trans (gamma0_le_of_dvd hMN)) f) =
      pullback (h0.trans (gamma0_le_of_dvd hMN)) (heckeGamma0 M p (heckeGamma0 M p f)) := by
  simp only [sumSqOp, Module.End.mul_apply]
  rw [← pullback_hecke hMN h1 h0 hp hpN, ← pullback_hecke hMN h1 h0 hp hpN,
    diamondH_pullback hMN h1 h0]

/-- **Monotonicity of `S_p`.** For `M ∣ N`, `Γ₁(N) ≤ H ≤ Γ₀(N)` and a prime `p ∤ N`,
`re tr(Tₚ² | S₂(Γ₀(M))) ≤ re tr(⟨p⟩⁻¹ Tₚ² | S₂(H))`, and the latter trace is real. -/
theorem trace_le_sumSq {M : ℕ} [NeZero M] (hMN : M ∣ N) (h1 : Gamma1 N ≤ H)
    (h0 : H ≤ Gamma0 N) {p : ℕ} [NeZero p] (hp : p.Prime) (hpN : p.Coprime N) :
    (LinearMap.trace ℂ (SH (Gamma0 M)) (heckeGamma0 M p * heckeGamma0 M p)).re ≤
        (LinearMap.trace ℂ (SH H) (sumSqOp h1 h0 p hpN)).re ∧
      (LinearMap.trace ℂ (SH H) (sumSqOp h1 h0 p hpN)).im = 0 := by
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le h1
  have : FiniteDimensional ℂ (SH H) := finiteDimensional_SH
  set ι := pullback (h0.trans (gamma0_le_of_dvd hMN)) with hι
  set T := heckeH h1 h0 p
  set T' := diamondH h1 h0 (ZMod.unitOfCoprime p hpN)⁻¹ * heckeH h1 h0 p
  have hT : ∀ w ∈ LinearMap.range ι, T w ∈ LinearMap.range ι := by
    rintro _ ⟨f, rfl⟩
    exact ⟨heckeGamma0 M p f, pullback_hecke hMN h1 h0 hp hpN f⟩
  have hT' : ∀ w ∈ LinearMap.range ι, T' w ∈ LinearMap.range ι := by
    rintro _ ⟨f, rfl⟩
    refine ⟨heckeGamma0 M p f, ?_⟩
    simp only [T', Module.End.mul_apply]
    rw [← pullback_hecke hMN h1 h0 hp hpN, diamondH_pullback hMN h1 h0]
  obtain ⟨hle, him⟩ := trace_restrict_le (peterssonCoreH h1) T T'
    (peterssonCoreH_adj h1 h0 hpN) (LinearMap.range ι) hT hT'
  let e : SH (Gamma0 M) ≃ₗ[ℂ] LinearMap.range ι :=
    LinearEquiv.ofInjective ι (pullback_injective _)
  have hconj : (T' * T).restrict (fun w hw ↦ hT' _ (hT w hw)) =
      e.conj (heckeGamma0 M p * heckeGamma0 M p) := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    apply Subtype.ext
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply, LinearMap.coe_restrict_apply]
    exact sumSqOp_pullback hMN h1 h0 hp hpN z
  rw [hconj, LinearMap.trace_conj'] at hle
  exact ⟨hle, him⟩

/-! ### The paper's case: `S₂(Γ₀(105)) ↪ S₂(Γ_Δ(N))` for `105 ∣ N`, `11 ∤ N` -/

/-- The actual space `S₂(Γ₀(105))`, trivial character. Same type as `Trace105.S`. -/
abbrev S105 := CuspForm ((Gamma0 105).map (mapGL ℝ)) 2

/-- The actual `T₁₁` on `S₂(Γ₀(105))` (restriction of Tau Ceti's `T₁₁` on `S₂(Γ₁(105))`). -/
def T105 : Module.End ℂ S105 := heckeGamma0 105 11

/-- The intermediate space `S₂(Γ_Δ(N))`. -/
abbrev SDelta (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :=
  CuspForm ((Paper60.gammaDelta N Δ).map (mapGL ℝ)) 2

/-- The actual `T₁₁` on `S₂(Γ_Δ(N))`. -/
def TDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Module.End ℂ (SDelta N Δ) :=
  heckeH (Paper60.gamma1_le_gammaDelta N Δ) (Paper60.gammaDelta_le_gamma0 N Δ) 11

theorem coprime_eleven {N : ℕ} (h11 : ¬ 11 ∣ N) : Nat.Coprime 11 N :=
  (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h11

/-- The operator `⟨11⟩⁻¹ T₁₁²` on `S₂(Γ_Δ(N))`; its trace is the paper's `S₁₁`. -/
def S11Op (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (h11 : ¬ 11 ∣ N) :
    Module.End ℂ (SDelta N Δ) :=
  sumSqOp (Paper60.gamma1_le_gammaDelta N Δ) (Paper60.gammaDelta_le_gamma0 N Δ) 11
    (coprime_eleven h11)

/-- The pull-back `S₂(Γ₀(105)) → S₂(Γ_Δ(N))`, `f ↦ f`. -/
def pullback105 (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) (h105 : 105 ∣ N) : S105 →ₗ[ℂ] SDelta N Δ :=
  pullback ((Paper60.gammaDelta_le_gamma0 N Δ).trans (gamma0_le_of_dvd h105))

theorem coe_pullback105 (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) (h105 : 105 ∣ N) (f : S105) :
    ⇑(pullback105 N Δ h105 f) = ⇑f := rfl

/-- **Endpoint.** For `105 ∣ N` (`N ≠ 0`), `11 ∤ N` and every `Δ ≤ (ℤ/N)ˣ`:
the pull-back `S₂(Γ₀(105)) → S₂(Γ_Δ(N))` is injective and intertwines the actual `T₁₁`
operators, and `re tr(T₁₁² | S₂(Γ₀(105))) ≤ re S₁₁`, where
`S₁₁ = tr(⟨11⟩⁻¹ T₁₁² | S₂(Γ_Δ(N)))` is real. -/
theorem result (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (h105 : 105 ∣ N)
    (h11 : ¬ 11 ∣ N) :
    Function.Injective (pullback105 N Δ h105) ∧
      (∀ f : S105, pullback105 N Δ h105 (T105 f) = TDelta N Δ (pullback105 N Δ h105 f)) ∧
      (LinearMap.trace ℂ S105 (T105 * T105)).re ≤
        (LinearMap.trace ℂ (SDelta N Δ) (S11Op N Δ h11)).re ∧
      (LinearMap.trace ℂ (SDelta N Δ) (S11Op N Δ h11)).im = 0 := by
  have hp : Nat.Prime 11 := by norm_num
  refine ⟨pullback_injective _, fun f ↦ ?_,
    trace_le_sumSq h105 _ _ hp (coprime_eleven h11)⟩
  exact pullback_hecke h105 (Paper60.gamma1_le_gammaDelta N Δ)
    (Paper60.gammaDelta_le_gamma0 N Δ) hp (coprime_eleven h11) f

/-- **Conditional consequence.** Given the source trace `tr(T₁₁² | S₂(Γ₀(105))) = 148`
(the Trace105 target, see `CheckTrace105.lean` for `Trace105.T = T105`), every such
`Γ_Δ(N)` has `S₁₁ > 144 = (11 + 1)²`. -/
theorem S11_gt_of_trace (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (h105 : 105 ∣ N)
    (h11 : ¬ 11 ∣ N) (hsrc : LinearMap.trace ℂ S105 (T105 * T105) = 148) :
    ((11 + 1 : ℝ) ^ 2 < (LinearMap.trace ℂ (SDelta N Δ) (S11Op N Δ h11)).re) ∧
      (LinearMap.trace ℂ (SDelta N Δ) (S11Op N Δ h11)).im = 0 := by
  obtain ⟨-, -, hle, him⟩ := result N Δ h105 h11
  rw [hsrc] at hle
  refine ⟨?_, him⟩
  have : ((148 : ℂ)).re = 148 := by norm_num
  rw [this] at hle
  linarith

end
end Paper60.IndependentWork.HeckeInclusion
