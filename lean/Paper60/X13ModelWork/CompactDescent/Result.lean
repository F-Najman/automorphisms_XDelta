import Paper60.IndependentWork.X13Hyperelliptic.Result
import Paper60.IndependentWork.X13BranchStabilizer.Result
import Paper60.CompactCurve
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension

/-!
# Compact descent of the level-13 coordinates (stage `CompactDescent`, parent P12)

Let `X₁(13) = Analytic.Curve (Gamma1 13)` be the compactified analytic quotient
`Γ₁(13) \ (ℍ ∪ ℙ¹(ℚ))` of Paper 60. The X13Hyperelliptic stage defined Γ₁(13)-invariant
holomorphic functions `xCoord = U13` and `yCoord = 2 W13 + 1 + U13² − U13³` on `ℍ`, where
`U13 τ = Ut (13 τ)` and `W13 τ = Wt (13 τ)` are Siegel products in the variable `w = 13 τ`,
and proved `yCoord² = f₁₃ (xCoord)` on `ℍ`.

Here we construct meromorphic functions `xMero`, `yMero` on `X₁(13)` whose pullbacks to `ℍ`
are exactly `xCoord`, `yCoord`, and prove `yMero ^ 2 = f₁₃ (xMero)` in the field of meromorphic
functions on `X₁(13)`.

## Method

1. `meromorphicOfInvariant`: for **any** finite-index `H ≤ SL(2, ℤ)`, a holomorphic
   `H`-invariant `f : ℍ → ℂ` with `f ∘ γ = O(exp (c Im τ))` at `i∞` for every `γ ∈ SL(2, ℤ)`
   defines a meromorphic function on `Analytic.Curve H`. Every cusp of `H` is `γ ∞`
   (`Subgroup.cuspOrbitOfSL2Z_surjective`), and we use the normalized cusp datum with scaling
   `γ⁻¹` (`Subgroup.IsCuspPoint.exists_cuspDatum`), whatever its width.
2. **The change of variable `w = 13 τ`.** For `γ ∈ SL(2, ℤ)` we write
   `13 · (γ τ) = γ' · (a τ + b)` with `γ' ∈ SL(2, ℤ)` and `a ∈ {13, 1/13}`
   (`scale_smul_eq`): if `13 ∣ γ₁₀` then `a = 13`, `b = 0`; otherwise a Bézout relation
   `13 γ₀₀ u + γ₁₀ v = 1` gives `γ' = (13γ₀₀, −v; γ₁₀, u)` and `a = 1/13`.
   Hence the growth of the Siegel monomials at every cusp in the `w`-variable
   (`prod_sg_smul_isBigO`) gives growth of `U13`, `W13` at every cusp in the `τ`-variable.
-/

namespace Paper60.X13ModelWork.CompactDescent

open Asymptotics Filter UpperHalfPlane CongruenceSubgroup Matrix
open Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
open Paper60.IndependentWork.X13Hyperelliptic
open scoped Manifold MatrixGroups Real

noncomputable section

/-! ## 1. Meromorphic functions on `X_H` from invariant functions on `ℍ` -/

section General

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] {f : ℍ → ℂ}

/-- Moderate growth at every cusp: `f ∘ γ = O(exp (c Im τ))` at `i∞` for all `γ ∈ SL(2, ℤ)`. -/
def CuspGrowth (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), ∃ c : ℝ, (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)

omit [H.FiniteIndex] in
theorem apply_smul_of_mem_map (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) {g : PSL(2, ℝ)}
    (hg : g ∈ H.map sl2zToPSL2R) (τ : ℍ) : f (g • τ) = f τ := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [UpperHalfPlane.sl2zToPSL2R_smul, hinv γ hγ]

/-- An `H`-invariant function as a function on `X_H`, with value `0` at the cusps. -/
def compactifiedOfInvariant (f : ℍ → ℂ) (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) :
    Analytic.Curve H → ℂ
  | .ofQuotient p => Quotient.lift f (fun _ _ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact apply_smul_of_mem_map H hinv g.property _) p
  | .ofCusp _ => 0

omit [H.FiniteIndex] in
theorem compactifiedOfInvariant_ofQuotient_mk (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (τ : ℍ) : compactifiedOfInvariant H f hinv (ofQuotient (Quotient.mk _ τ)) = f τ :=
  rfl

omit [H.FiniteIndex] in
theorem continuousAt_compactifiedOfInvariant_ofQuotient (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (p : MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) :
    ContinuousAt (compactifiedOfInvariant H f hinv) (ofQuotient p) :=
  isOpenEmbedding_ofQuotient.continuousAt_iff.mp <| Continuous.continuousAt <|
    isQuotientMap_quotient_mk'.continuous_iff
      (g := compactifiedOfInvariant H f hinv ∘ ofQuotient) |>.mpr <|
        hf.continuous.congr fun τ ↦ (compactifiedOfInvariant_ofQuotient_mk H hinv τ).symm

/-- `exp (c t) ≤ exp (2π k t / w)` for `t > 0` and `k = ⌈c w / 2π⌉`. -/
theorem exp_le_exp_ceil {c w : ℝ} (hw : 0 < w) (τ : ℍ) :
    Real.exp (c * τ.im) ≤
      Real.exp (2 * π * ((⌈c * w / (2 * π)⌉ : ℤ) : ℝ) * τ.im / w) := by
  rw [Real.exp_le_exp]
  have hc : c ≤ 2 * π * ⌈c * w / (2 * π)⌉ / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  calc c * τ.im ≤ 2 * π * ⌈c * w / (2 * π)⌉ / w * τ.im :=
        mul_le_mul_of_nonneg_right hc τ.im_pos.le
    _ = _ := by ring

/-- Meromorphy on all of `X_H`, at the ordinary points and at **every** cusp. -/
theorem meromorphicAt_compactifiedOfInvariant (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) (hgrowth : CuspGrowth f)
    (x : Analytic.Curve H) :
    RiemannSurface.MeromorphicAt (compactifiedOfInvariant H f hinv) x := by
  refine Fuchsian.meromorphicAt_of_forall_isBigO (compactifiedOfInvariant_ofQuotient_mk H hinv)
    (fun τ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf)) (fun C ↦ ?_) x
  obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
  obtain ⟨c, hc⟩ := hgrowth γ
  obtain ⟨D, hDc, hDs⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (by rw [inv_smul_smul])
  refine ⟨D, ⌈c * D.width / (2 * π)⌉, ?_, .of_forall fun τ ↦ hf _, ?_⟩
  · apply Subtype.ext
    rw [D.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]
  · rw [hDs, inv_inv]
    simp only [UpperHalfPlane.sl2zToPSL2R_smul]
    refine hc.trans (isBigO_of_le _ fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_le_exp_ceil D.width_pos τ

/-- **A meromorphic function on `X_H` from an invariant function on `ℍ`.** -/
def meromorphicOfInvariant (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) (hgrowth : CuspGrowth f) :
    MeromorphicFunction (Analytic.Curve H) :=
  MeromorphicFunction.ofMeromorphic (meromorphicAt_compactifiedOfInvariant H hf hinv hgrowth)

/-- The value of `meromorphicOfInvariant f` at the orbit of `τ` is `f τ`. -/
theorem meromorphicOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) (hgrowth : CuspGrowth f) (τ : ℍ) :
    meromorphicOfInvariant H f hf hinv hgrowth (ofQuotient (Quotient.mk _ τ)) = (f τ : OnePoint ℂ) :=
  MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
    (continuousAt_compactifiedOfInvariant_ofQuotient H hf hinv _)

theorem finitePart_meromorphicOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) (hgrowth : CuspGrowth f) (τ : ℍ) :
    (meromorphicOfInvariant H f hf hinv hgrowth).finitePart (ofQuotient (Quotient.mk _ τ)) =
      f τ :=
  MeromorphicFunction.finitePart_of_eq_coe
    (meromorphicOfInvariant_ofQuotient_mk H hf hinv hgrowth τ)

end General

/-! ## 2. Closure properties of moderate growth -/

section Growth

theorem isBigO_exp_mono {f : ℍ → ℂ} {c c' : ℝ} (hcc : c ≤ c')
    (hf : f =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (c' * τ.im) := by
  refine hf.trans (isBigO_of_le _ fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hcc τ.im_pos.le

theorem cuspGrowth_const (a : ℂ) : CuspGrowth fun _ ↦ a := by
  intro γ
  refine ⟨0, ?_⟩
  simpa using isBigO_const_one ℂ a atImInfty

theorem CuspGrowth.add {f g : ℍ → ℂ} (hf : CuspGrowth f) (hg : CuspGrowth g) :
    CuspGrowth fun τ ↦ f τ + g τ := by
  intro γ
  obtain ⟨c, hc⟩ := hf γ
  obtain ⟨d, hd⟩ := hg γ
  exact ⟨max c d, (isBigO_exp_mono (le_max_left c d) hc).add
    (isBigO_exp_mono (le_max_right c d) hd)⟩

theorem CuspGrowth.neg {f : ℍ → ℂ} (hf : CuspGrowth f) : CuspGrowth fun τ ↦ -f τ := by
  intro γ
  obtain ⟨c, hc⟩ := hf γ
  exact ⟨c, hc.neg_left⟩

theorem CuspGrowth.sub {f g : ℍ → ℂ} (hf : CuspGrowth f) (hg : CuspGrowth g) :
    CuspGrowth fun τ ↦ f τ - g τ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem CuspGrowth.mul {f g : ℍ → ℂ} (hf : CuspGrowth f) (hg : CuspGrowth g) :
    CuspGrowth fun τ ↦ f τ * g τ := by
  intro γ
  obtain ⟨c, hc⟩ := hf γ
  obtain ⟨d, hd⟩ := hg γ
  refine ⟨c + d, (hc.mul hd).congr_right fun τ ↦ ?_⟩
  rw [← Real.exp_add]
  ring_nf

theorem CuspGrowth.pow {f : ℍ → ℂ} (hf : CuspGrowth f) (n : ℕ) :
    CuspGrowth fun τ ↦ f τ ^ n := by
  induction n with
  | zero => simpa using cuspGrowth_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Growth

/-! ## 3. The change of variable `w = 13 τ` -/

section Scale

/-- The affine map `τ ↦ a τ + b` of `ℍ`, for `a > 0`. -/
def aff (a b : ℝ) (ha : 0 < a) (τ : ℍ) : ℍ :=
  ⟨(a : ℂ) * τ + b, by simpa using mul_pos ha τ.im_pos⟩

@[simp] theorem coe_aff (a b : ℝ) (ha : 0 < a) (τ : ℍ) :
    (aff a b ha τ : ℂ) = (a : ℂ) * τ + b := rfl

theorem aff_im (a b : ℝ) (ha : 0 < a) (τ : ℍ) : (aff a b ha τ).im = a * τ.im := by
  change ((a : ℂ) * τ + b).im = a * τ.im
  simp

theorem tendsto_aff (a b : ℝ) (ha : 0 < a) :
    Tendsto (aff a b ha) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have : (UpperHalfPlane.im ∘ aff a b ha) = fun τ ↦ a * τ.im := funext (aff_im a b ha)
  rw [this]
  exact (tendsto_comap.const_mul_atTop ha)

/-- **The change of variable.** For every `γ ∈ SL(2, ℤ)` there are `γ' ∈ SL(2, ℤ)` and an affine
map `τ ↦ a τ + b` with `a ∈ {13, 1/13}` such that `13 · (γ τ) = γ' (a τ + b)`. -/
theorem scale_smul_eq (γ : SL(2, ℤ)) :
    ∃ (γ' : SL(2, ℤ)) (a b : ℝ) (ha : 0 < a),
      ∀ τ : ℍ, scale 13 (γ • τ) = γ' • aff a b ha τ := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  by_cases h13 : (13 : ℤ) ∣ γ 1 0
  · obtain ⟨k, hk⟩ := h13
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 13 * γ 0 1; k, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + (γ 0 1) * hk⟩
    refine ⟨γ', 13, 0, by norm_num, fun τ ↦ ?_⟩
    apply UpperHalfPlane.ext
    rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_aff]
    simp [γ', hk]
    ring
  · have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have h1 : IsCoprime (13 : ℤ) (γ 1 0) := (hp.irreducible.coprime_iff_not_dvd).mpr h13
    have h2 : IsCoprime (γ 0 0) (γ 1 0) := ⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩
    obtain ⟨u, v, huv⟩ := h1.mul_left h2
    set b : ℤ := 13 * γ 0 1 * u + γ 1 1 * v with hb
    let γ' : SL(2, ℤ) := ⟨!![13 * γ 0 0, -v; γ 1 0, u], by
      rw [Matrix.det_fin_two_of]
      linear_combination huv⟩
    have e1 : γ 0 0 * b - v = γ 0 1 := by
      rw [hb]; linear_combination (γ 0 1) * huv + v * hdet
    have e2 : γ 1 0 * b + 13 * u = γ 1 1 := by
      rw [hb]; linear_combination (γ 1 1) * huv - 13 * u * hdet
    have e1' : ((γ 0 0 : ℤ) : ℂ) * b - v = γ 0 1 := by exact_mod_cast e1
    have e2' : ((γ 1 0 : ℤ) : ℂ) * b + 13 * u = γ 1 1 := by exact_mod_cast e2
    refine ⟨γ', 1 / 13, b / 13, by norm_num, fun τ ↦ ?_⟩
    apply UpperHalfPlane.ext
    rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_aff]
    simp only [γ', Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      algebraMap_int_eq, eq_intCast]
    push_cast
    have hnum : (13 * (γ 0 0 : ℂ)) * ((1 / 13 : ℂ) * τ + b / 13) + -(v : ℂ) =
        (γ 0 0 : ℂ) * τ + γ 0 1 := by
      rw [← e1']; ring
    have hden : (γ 1 0 : ℂ) * ((1 / 13 : ℂ) * τ + b / 13) + u =
        ((γ 1 0 : ℂ) * τ + γ 1 1) / 13 := by
      rw [← e2']; ring
    rw [hnum, hden, div_div_eq_mul_div]
    ring

/-- **Growth survives the change of variable `w = 13 τ`.** If `F` has moderate growth at every
cusp in the variable `w`, then `τ ↦ F (13 τ)` has moderate growth at every cusp in `τ`. -/
theorem cuspGrowth_comp_scale {F : ℍ → ℂ} (hF : CuspGrowth F) :
    CuspGrowth fun τ ↦ F (scale 13 τ) := by
  intro γ
  obtain ⟨γ', a, b, ha, h⟩ := scale_smul_eq γ
  obtain ⟨c, hc⟩ := hF γ'
  refine ⟨c * a, ?_⟩
  have := hc.comp_tendsto (tendsto_aff a b ha)
  simp only [Function.comp_def, aff_im] at this
  refine this.congr (fun τ ↦ (congrArg F (h τ)).symm) (fun τ ↦ by ring_nf)

end Scale

/-! ## 4. The coordinates on `X₁(13)` -/

section Coordinates

open Paper60.IndependentWork TauCeti.ModularForm

/-- Growth of the Siegel products `Ut`, `Wt`, … (variable `w = 13 τ`) at every cusp `γ ∞`. -/
theorem cuspGrowth_siegelProd (e : Fin 6 → ℤ) :
    CuspGrowth (siegelProd 13 Finset.univ idx e) := fun γ ↦
  ⟨_, (prod_sg_smul_isBigO γ e).congr_left fun _ ↦ (siegelProd_eq _ _ _ _).symm⟩

/-- Growth of the generalized-eta products `τ ↦ ∏ g_{(a/13,0)}(13 τ)^{e_a}` at every cusp. -/
theorem cuspGrowth_etaProd (e : Fin 6 → ℤ) : CuspGrowth (etaProd 13 Finset.univ idx e) :=
  cuspGrowth_comp_scale (cuspGrowth_siegelProd e)

theorem cuspGrowth_U13 : CuspGrowth U13 := cuspGrowth_etaProd eU
theorem cuspGrowth_W13 : CuspGrowth W13 := cuspGrowth_etaProd eW
theorem cuspGrowth_xCoord : CuspGrowth xCoord := cuspGrowth_U13

theorem cuspGrowth_yCoord : CuspGrowth yCoord :=
  ((((cuspGrowth_const 2).mul cuspGrowth_W13).add (cuspGrowth_const 1)).add
    (cuspGrowth_U13.pow 2)).sub (cuspGrowth_U13.pow 3)

/-- The generalized-eta products of level 13 are holomorphic on `ℍ`. -/
theorem mdifferentiable_etaProd (e : Fin 6 → ℤ) : MDiff (etaProd 13 Finset.univ idx e) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hmaps : Set.MapsTo (fun z : ℂ ↦ 13 * z) {z : ℂ | 0 < z.im} {z | 0 < z.im} :=
    fun z hz ↦ by
      simpa using mul_pos (by norm_num : (0 : ℝ) < 13) hz
  have hd : ∀ a : Fin 6, DifferentiableOn ℂ
      (fun z : ℂ ↦ siegelFunction (rv (idx a)) (13 * z) ^ e a) {z | 0 < z.im} := fun a ↦
    ((differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ siegelFunction_ne_zero (rv_ne_intCast (idx_not_dvd a)) hz)).comp
      ((differentiable_id.const_mul (13 : ℂ)).differentiableOn) hmaps
  have hp : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∏ a : Fin 6, siegelFunction (rv (idx a)) (13 * z) ^ e a) {z | 0 < z.im} :=
    DifferentiableOn.fun_finsetProd fun a _ ↦ hd a
  refine hp.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, etaProd, siegelProd_eq, sg, coe_scale,
    ofComplex_apply_of_im_pos hz]
  norm_num

theorem mdifferentiable_xCoord : MDiff xCoord := mdifferentiable_etaProd eU

theorem mdifferentiable_yCoord : MDiff yCoord := by
  have hU := mdifferentiable_etaProd eU
  have hW := mdifferentiable_etaProd eW
  rw [UpperHalfPlane.mdifferentiable_iff] at hU hW ⊢
  exact ((((hW.const_mul 2).add_const 1).add (hU.pow 2)).sub (hU.pow 3)).congr fun z _ ↦ rfl

/-- **The meromorphic function `x` on the compact curve `X₁(13)`.** -/
def xMero : MeromorphicFunction (Analytic.Curve (Gamma1 13)) :=
  meromorphicOfInvariant (Gamma1 13) xCoord mdifferentiable_xCoord
    (fun _ hγ τ ↦ xCoord_smul hγ τ) cuspGrowth_xCoord

/-- **The meromorphic function `y` on the compact curve `X₁(13)`.** -/
def yMero : MeromorphicFunction (Analytic.Curve (Gamma1 13)) :=
  meromorphicOfInvariant (Gamma1 13) yCoord mdifferentiable_yCoord
    (fun _ hγ τ ↦ yCoord_smul hγ τ) cuspGrowth_yCoord

theorem xMero_ofQuotient_mk (τ : ℍ) :
    xMero (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ) :=
  meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ

theorem yMero_ofQuotient_mk (τ : ℍ) :
    yMero (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ) :=
  meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The pullback of `xMero` to `ℍ` along `ℍ → Y₁(13) ⊂ X₁(13)` is exactly `xCoord`. -/
theorem pullback_xMero :
    (fun τ : ℍ ↦ xMero.finitePart (ofQuotient (Quotient.mk _ τ))) = xCoord :=
  funext fun τ ↦ finitePart_meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The pullback of `yMero` to `ℍ` is exactly `yCoord`. -/
theorem pullback_yMero :
    (fun τ : ℍ ↦ yMero.finitePart (ofQuotient (Quotient.mk _ τ))) = yCoord :=
  funext fun τ ↦ finitePart_meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- Uniqueness: a meromorphic function on `X₁(13)` pulling back to `xCoord` is `xMero`. -/
theorem eq_xMero {F : MeromorphicFunction (Analytic.Curve (Gamma1 13))}
    (hF : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ)) : F = xMero :=
  Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ by
    rw [hF, xMero_ofQuotient_mk]

/-- Uniqueness: a meromorphic function on `X₁(13)` pulling back to `yCoord` is `yMero`. -/
theorem eq_yMero {F : MeromorphicFunction (Analytic.Curve (Gamma1 13))}
    (hF : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ)) : F = yMero :=
  Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ by
    rw [hF, yMero_ofQuotient_mk]

theorem f13_eq_aeval {A : Type*} [CommRing A] [Algebra ℂ A] (a : A) :
    SmallX1Models.f13 a = Polynomial.aeval a (SmallX1Models.f13Poly ℂ) := by
  simp [SmallX1Models.f13Poly, SmallX1Models.f13, map_ofNat]

/-- **The sextic relation in the function field of `X₁(13)`**, polynomial form. -/
theorem yMero_sq_eq_aeval : yMero ^ 2 = Polynomial.aeval xMero (SmallX1Models.f13Poly ℂ) :=
  Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ by
    rw [MeromorphicFunction.pow_apply_of_eq_coe (yMero_ofQuotient_mk τ),
      MeromorphicFunction.aeval_apply_of_eq_coe (xMero_ofQuotient_mk τ),
      SmallX1Models.eval_f13Poly, yCoord_sq_eq_f13]

/-- **The sextic relation `y² = f₁₃(x)` in the function field of `X₁(13)`.** -/
theorem yMero_sq_eq_f13 : yMero ^ 2 = SmallX1Models.f13 xMero := by
  rw [f13_eq_aeval, yMero_sq_eq_aeval]

/-- **Stage endpoint.** On the compact analytic curve `X₁(13) = Analytic.Curve (Gamma1 13)`,
the meromorphic functions `xMero`, `yMero` pull back along `ℍ → X₁(13)` exactly to `xCoord`,
`yCoord` (and are the unique such meromorphic functions), and satisfy `y² = f₁₃(x)` in the field
of meromorphic functions on `X₁(13)`. -/
theorem result :
    (∀ τ : ℍ, xMero (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ)) ∧
    (∀ τ : ℍ, yMero (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ)) ∧
    (fun τ : ℍ ↦ xMero.finitePart (ofQuotient (Quotient.mk _ τ))) = xCoord ∧
    (fun τ : ℍ ↦ yMero.finitePart (ofQuotient (Quotient.mk _ τ))) = yCoord ∧
    (∀ F : MeromorphicFunction (Analytic.Curve (Gamma1 13)),
      (∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ)) → F = xMero) ∧
    (∀ F : MeromorphicFunction (Analytic.Curve (Gamma1 13)),
      (∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ)) → F = yMero) ∧
    yMero ^ 2 = SmallX1Models.f13 xMero ∧
    yMero ^ 2 = Polynomial.aeval xMero (SmallX1Models.f13Poly ℂ) :=
  ⟨xMero_ofQuotient_mk, yMero_ofQuotient_mk, pullback_xMero, pullback_yMero,
    fun _ ↦ eq_xMero, fun _ ↦ eq_yMero, yMero_sq_eq_f13, yMero_sq_eq_aeval⟩

end Coordinates

end

end Paper60.X13ModelWork.CompactDescent
