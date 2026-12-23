import Paper60.OpusBases.W2.Canonical
import Mathlib.Analysis.Complex.Convex

/-! # Evaluating the ratios `f/g` on the interior

For a weight-two cusp form `g ≠ 0` on `H`, `rhoLinear g : S₂(H) → M(X(H))`, `f ↦ f/g`, is linear and
injective, and `rho g g = 1`. The zeros of `g` are nowhere dense in `ℍ` (`dense_ne_zero`), so
meromorphic functions agreeing at the images of the points where `g ≠ 0` are equal
(`ext_of_ne_zero`). `HasValOn g F v` records that `F` takes the value `v τ` at every such point; it
is closed under the ring operations, and `HasValOn.eq_zero` turns an identity of functions on `ℍ`
into an identity in the function field. `lift_independence_on` transfers linear independence from
modular forms to functions given by their quotients.
-/

namespace Paper60.OpusBases.W2

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient ModularForm
open MeromorphicFunction
open scoped MatrixGroups ModularForm Manifold Topology

noncomputable section

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]

local notation "G" => H.map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-! ### Linearity and injectivity -/

theorem mix_add (f f' g : CuspForm G 2) : mix (f + f') g = mix f g + mix f' g := by
  apply ext_interior
  intro τ
  rw [MeromorphicFunction.add_apply_of_eq_coe (mix_apply f g τ) (mix_apply f' g τ), mix_apply]
  refine congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) ?_
  simp only [_root_.add_apply]
  ring

theorem mix_smul (c : ℂ) (f g : CuspForm G 2) :
    mix (c • f) g = algebraMap ℂ (MeromorphicFunction (Analytic.Curve H)) c * mix f g := by
  apply ext_interior
  intro τ
  rw [MeromorphicFunction.mul_apply_of_eq_coe
    (congrFun (MeromorphicFunction.coe_algebraMap c) _) (mix_apply f g τ), mix_apply]
  refine congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) ?_
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **`f ↦ f/g` as a linear map.** -/
def rhoLinear (g : CuspForm G 2) : CuspForm G 2 →ₗ[ℂ] MeromorphicFunction (Analytic.Curve H) where
  toFun := rho g
  map_add' f f' := by rw [rho, rho, rho, mix_add, add_div]
  map_smul' c f := by rw [RingHom.id_apply, rho, rho, mix_smul, Algebra.smul_def, mul_div_assoc]

@[simp]
theorem rhoLinear_apply (g f : CuspForm G 2) : rhoLinear g f = rho g f := rfl

theorem rho_eq_zero_iff {g : CuspForm G 2} (hg : g ≠ 0) {f : CuspForm G 2} :
    rho g f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rho_zero g⟩
  by_contra hf
  have := rho_pow_six_mul (f := f) hg
  rw [h, zero_pow (by norm_num), zero_mul] at this
  exact sixth_ne_zero hf this.symm

theorem rhoLinear_injective {g : CuspForm G 2} (hg : g ≠ 0) : Function.Injective (rhoLinear g) :=
  (injective_iff_map_eq_zero _).mpr fun _ h ↦ (rho_eq_zero_iff hg).mp h

theorem mix_self (g : CuspForm G 2) : mix g g = sixth g := by
  apply ext_interior
  intro τ
  rw [mix_apply, sixth_apply]
  refine congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) ?_
  ring

/-- **`g/g = 1`.** -/
theorem rho_self {g : CuspForm G 2} (hg : g ≠ 0) : rho g g = 1 := by
  rw [rho, mix_self, div_self (sixth_ne_zero hg)]

/-- **`f/g` is not constant** unless `f` is a multiple of `g`. -/
theorem rho_notMem_range {g : CuspForm G 2} (hg : g ≠ 0) {f : CuspForm G 2}
    (hfg : ∀ κ : ℂ, f ≠ κ • g) :
    rho g f ∉ Set.range (algebraMap ℂ (MeromorphicFunction (Analytic.Curve H))) := by
  rintro ⟨κ, hκ⟩
  apply hfg κ
  apply rhoLinear_injective hg
  rw [map_smul, rhoLinear_apply, rhoLinear_apply, rho_self hg, ← hκ,
    Algebra.algebraMap_eq_smul_one]

/-! ### Ratios of forms of other weights -/

omit [H.FiniteIndex] in
private theorem weight_aux {k : ℤ} {n : ℕ} (hn : (n : ℤ) * k = 12) :
    k + ((n - 1 : ℕ) : ℤ) * k + -12 = 0 ∧ (n : ℤ) * k + -12 = 0 := by
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · simp at hn
    · omega
  constructor
  · push_cast [Nat.cast_sub hn1]
    linarith
  · linarith

/-- **`a/b` on `X(H)`** for weak forms `a`, `b` of weight `k` with `n k = 12`, as
`(a bⁿ⁻¹/Δ)/(bⁿ/Δ)`. For `k = 2` this is `rho`. -/
def ratioK {k : ℤ} (n : ℕ) (hn : (n : ℤ) * k = 12) {a b : ℍ → ℂ} (ha : IsWeakForm H k a)
    (hb : IsWeakForm H k b) : MeromorphicFunction (Analytic.Curve H) :=
  descend (a * b ^ (n - 1) * discriminant⁻¹)
      (isWeakForm_congr (weight_aux hn).1
        ((ha.mul (hb.pow (n - 1))).mul (isWeakForm_inv_discriminant.mono le_top))) /
    descend (b ^ n * discriminant⁻¹)
      (isWeakForm_congr (weight_aux hn).2
        ((hb.pow n).mul (isWeakForm_inv_discriminant.mono le_top)))

theorem ratioK_apply {k : ℤ} (n : ℕ) (hn : (n : ℤ) * k = 12) {a b : ℍ → ℂ}
    (ha : IsWeakForm H k a) (hb : IsWeakForm H k b) {τ : ℍ} (hτ : b τ ≠ 0) :
    ratioK n hn ha hb (pt H τ) = ((a τ / b τ : ℂ) : OnePoint ℂ) := by
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · simp at hn
    · omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd := discriminant_ne_zero τ
  rw [ratioK, div_eq_mul_inv, MeromorphicFunction.mul_apply_of_eq_coe (descend_apply _ _ τ)
    (MeromorphicFunction.inv_apply_of_eq_coe (descend_apply _ _ τ)
      (by simp [hτ, hd]))]
  refine congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Nat.add_sub_cancel]
  field_simp
  ring

/-! ### The points where `g` does not vanish -/

/-- **The zeros of `g ≠ 0` are nowhere dense.** -/
theorem dense_ne_zero {g : CuspForm G 2} (hg : g ≠ 0) : Dense {τ : ℍ | g τ ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨τ₀, hτ₀⟩
  by_contra hcon
  have hzero : ∀ τ ∈ U, g τ = 0 := fun τ hτ ↦ by
    by_contra h
    exact hcon ⟨τ, hτ, h⟩
  have han : AnalyticOnNhd ℂ ((g : ℍ → ℂ) ∘ ofComplex) {t : ℂ | 0 < t.im} :=
    fun t ht ↦ analyticAt_comp_ofComplex (ModularFormClass.holo g) ⟨t, ht⟩
  have hpc : IsPreconnected {t : ℂ | 0 < t.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hev : (g : ℍ → ℂ) ∘ ofComplex =ᶠ[𝓝 (τ₀ : ℂ)] 0 := by
    filter_upwards [(isOpenEmbedding_coe.isOpenMap U hU).mem_nhds
      (Set.mem_image_of_mem _ hτ₀)] with t ht
    obtain ⟨σ, hσ, rfl⟩ := ht
    simp [ofComplex_apply, hzero σ hσ]
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc τ₀.im_pos hev
  apply hg
  ext τ
  simpa [ofComplex_apply] using hall τ.im_pos

omit [H.FiniteIndex] in
theorem continuous_pt : Continuous (pt H) :=
  continuous_ofQuotient.comp continuous_quotient_mk'

omit [H.FiniteIndex] in
theorem denseRange_pt : DenseRange (pt H) := by
  have : pt H = ofQuotient ∘ Quotient.mk _ := rfl
  rw [DenseRange, this, (Quotient.mk_surjective).range_comp]
  exact dense_range_ofQuotient

/-- **Meromorphic functions agreeing where `g ≠ 0` are equal.** -/
theorem ext_of_ne_zero {g : CuspForm G 2} (hg : g ≠ 0)
    {F F' : MeromorphicFunction (Analytic.Curve H)}
    (he : ∀ τ : ℍ, g τ ≠ 0 → F (pt H τ) = F' (pt H τ)) : F = F' := by
  apply MeromorphicFunction.ext
  have hd : Dense (pt H '' {τ | g τ ≠ 0}) :=
    denseRange_pt.dense_image continuous_pt (dense_ne_zero hg)
  exact congrFun (F.continuous.ext_on hd F'.continuous (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact he τ hτ))

/-! ### Values on the interior -/

/-- `F` takes the finite value `v τ` at the image of every `τ` with `g τ ≠ 0`. -/
def HasValOn (g : CuspForm G 2) (F : MeromorphicFunction (Analytic.Curve H)) (v : ℍ → ℂ) :
    Prop :=
  ∀ τ, g τ ≠ 0 → F (pt H τ) = ((v τ : ℂ) : OnePoint ℂ)

namespace HasValOn

variable {g : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2}
  {F F' : MeromorphicFunction (Analytic.Curve H)} {v v' : ℍ → ℂ}

theorem add (h : HasValOn g F v) (h' : HasValOn g F' v') : HasValOn g (F + F') (v + v') :=
  fun τ hτ ↦ add_apply_of_eq_coe (h τ hτ) (h' τ hτ)

theorem sub (h : HasValOn g F v) (h' : HasValOn g F' v') : HasValOn g (F - F') (v - v') :=
  fun τ hτ ↦ sub_apply_of_eq_coe (h τ hτ) (h' τ hτ)

theorem neg (h : HasValOn g F v) : HasValOn g (-F) (-v) :=
  fun τ hτ ↦ neg_apply_of_eq_coe (h τ hτ)

theorem mul (h : HasValOn g F v) (h' : HasValOn g F' v') : HasValOn g (F * F') (v * v') :=
  fun τ hτ ↦ mul_apply_of_eq_coe (h τ hτ) (h' τ hτ)

theorem pow (h : HasValOn g F v) (n : ℕ) : HasValOn g (F ^ n) (v ^ n) :=
  fun τ hτ ↦ pow_apply_of_eq_coe (h τ hτ) n

theorem const (c : ℂ) :
    HasValOn g (algebraMap ℂ (MeromorphicFunction (Analytic.Curve H)) c) (fun _ ↦ c) :=
  fun τ _ ↦ congrFun (MeromorphicFunction.coe_algebraMap c) (pt H τ)

theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    HasValOn g (OfNat.ofNat n : MeromorphicFunction (Analytic.Curve H))
      (fun _ ↦ (OfNat.ofNat n : ℂ)) := fun τ _ ↦ by
  rw [show (OfNat.ofNat n : MeromorphicFunction (Analytic.Curve H)) =
    algebraMap ℂ _ (OfNat.ofNat n) from (map_ofNat _ n).symm]
  exact congrFun (MeromorphicFunction.coe_algebraMap (OfNat.ofNat n : ℂ)) (pt H τ)

theorem one : HasValOn g (1 : MeromorphicFunction (Analytic.Curve H)) (fun _ ↦ 1) := fun τ _ ↦ by
  rw [← map_one (algebraMap ℂ (MeromorphicFunction (Analytic.Curve H)))]
  exact congrFun (MeromorphicFunction.coe_algebraMap (1 : ℂ)) (pt H τ)

theorem rho (f : CuspForm G 2) : HasValOn g (W2.rho g f) (fun τ ↦ f τ / g τ) :=
  fun _ hτ ↦ rho_apply g f hτ

theorem ratioK {k : ℤ} (n : ℕ) (hn : (n : ℤ) * k = 12) {a b : ℍ → ℂ}
    (ha : IsWeakForm H k a) (hb : IsWeakForm H k b) (hb0 : ∀ τ, g τ ≠ 0 → b τ ≠ 0) :
    HasValOn g (W2.ratioK n hn ha hb) (fun τ ↦ a τ / b τ) :=
  fun τ hτ ↦ ratioK_apply n hn ha hb (hb0 τ hτ)

/-- **Identities of functions on `ℍ` give identities in the function field.** -/
theorem eq_zero (hg : g ≠ 0) (h : HasValOn g F v) (hv : ∀ τ, g τ ≠ 0 → v τ = 0) : F = 0 := by
  apply ext_of_ne_zero hg
  intro τ hτ
  rw [h τ hτ, hv τ hτ, zero_apply']

end HasValOn

/-- **Independence of quotients.** If modular forms `mᵢ` are linearly independent and `xᵢ` takes
the value `mᵢ(τ)/d(τ)` wherever `g(τ) ≠ 0`, with `d(τ) ≠ 0` there, then the `xᵢ` are linearly
independent. -/
theorem lift_independence_on {ι : Type*} [Fintype ι] {k : ℤ} {g : CuspForm G 2} (hg : g ≠ 0)
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → MeromorphicFunction (Analytic.Curve H)) (d : ℍ → ℂ)
    (hd : ∀ τ, g τ ≠ 0 → d τ ≠ 0) (hx : ∀ i, HasValOn g (x i) (fun τ ↦ m i τ / d τ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  have hzero : ∀ τ, g τ ≠ 0 → (∑ i, c i • m i) τ = 0 := by
    intro τ hτ
    let ev : ModularForm G k →ₗ[ℂ] ℂ :=
      { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change ev _ = 0
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    have he (i : ι) (_ : i ∈ Finset.univ) :
        (c i • x i) (pt H τ) = ((c i * (ev (m i) / d τ) : ℂ) : OnePoint ℂ) := by
      rw [Algebra.smul_def]
      exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (c i)) _) (hx i τ hτ)
    have e := sum_apply_of_eq_coe he
    rw [hc, zero_apply'] at e
    have e' := (OnePoint.coe_injective e).symm
    simpa [← mul_div_assoc, ← Finset.sum_div, hd τ hτ, div_eq_zero_iff] using e'
  ext τ
  have hcont : Continuous (fun τ ↦ (∑ i, c i • m i) τ) :=
    (ModularFormClass.holo (∑ i, c i • m i)).continuous
  have := hcont.ext_on (dense_ne_zero hg) continuous_const (fun τ hτ ↦ hzero τ hτ)
  rw [zero_apply]
  exact congrFun this τ

end

end Paper60.OpusBases.W2
