import Paper60.NextCountsWork.L21Model

/-! # The model `y² = x⁷ + 69x⁴ + 1008x` in the function field of the actual curve `X_Δ(21)`

Ratios of weight-`12` forms by the level-one discriminant descend to meromorphic functions on
`X21 = Analytic.Curve H` (as in `Exceptional37Work/Model37.lean`).  With `a = AB⁵/Δ`, `b = B⁶/Δ`,
`w = WAB²/Δ`, the weight-`14` relation of `L21Model.lean` gives `λw²b⁵ = ca⁷ + 69a⁴b³ + c̄ab⁶`,
and `x = κa/b`, `y = μw/b` (`κ³ = c`, `μ² = λκc`, `cc̄ = 1008`) satisfy
`y² = x⁷ + 69x⁴ + 1008x`.  `x` is not constant: the `q⁶, q⁷` coefficients of `AB⁵` and `B⁶`
are not proportional. -/

namespace Paper60.L21

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open Matrix.SpecialLinearGroup ModularForm Polynomial Data
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

private theorem weakRatioMF {k : ℤ} (f g : ModularForm HG k) (hg : ∀ τ, g τ ≠ 0) :
    IsWeakForm H 0 ((f : ℍ → ℂ) / (g : ℍ → ℂ)) := by
  have hsl (s : SL(2, ℤ)) : ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s =
      ((f : ℍ → ℂ) ∣[k] s) / ((g : ℍ → ℂ) ∣[k] s) := by
    simpa only [sub_self] using _root_.ModularForm.div_slash_SL2 k k s (f : ℍ → ℂ) (g : ℍ → ℂ)
  have hins : ∀ s ∈ H,
      ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s = (f : ℍ → ℂ) / (g : ℍ → ℂ) := by
    intro s hs
    rw [hsl, (ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hs,
      (ModularFormClass.isWeakForm (Γ := H) g).slash_eq _ hs]
  refine TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨(ModularFormClass.holo f).div (ModularFormClass.holo g) hg, hins, ?_⟩
  intro s
  refine ⟨H.strictLevel, H.strictLevel_pos, TauCeti.periodic_slash_comp_ofComplex hins s, ?_⟩
  rw [hsl]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := H) f s).meromorphicAt
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := H) g s).meromorphicAt

/-- The descended ratio `f / g` on `X21`. -/
def ratioMF {k : ℤ} (f g : ModularForm HG k) (hg : ∀ τ, g τ ≠ 0) : K21 :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose

theorem ratioMF_apply {k : ℤ} (f g : ModularForm HG k) (hg : ∀ τ, g τ ≠ 0) (τ : ℍ) :
    ratioMF f g hg (ofQuotient (Quotient.mk _ τ)) = ((f τ / g τ : ℂ) : OnePoint ℂ) :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose_spec τ

theorem ext_onInterior {F G : K21}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- The discriminant, restricted to `Γ_Δ(21)`. -/
def Dl : ModularForm HG 12 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) (CuspForm.toModularFormₗ CuspForm.discriminant)

theorem Dl_ne_zero (τ : ℍ) : Dl τ ≠ 0 := ModularForm.discriminant_ne_zero τ

/-! ### The weight-twelve forms `AB⁵`, `B⁶`, `WAB²` -/

def B5f : ModularForm G1 10 := B4f.mul B1
def NAf : ModularForm G1 12 := A1.mul B5f
def NBf : ModularForm G1 12 := B4f.mul B2f
def AB2f : ModularForm G1 6 := A1.mul B2f
def NWf : ModularForm G1 12 := W1.mul AB2f

theorem hB5 : IsH 10 ⇑B5f := (hB4.mulMF isH_B1 :)
theorem hNA : IsH 12 ⇑NAf := (isH_A1.mulMF hB5 :)
theorem hNB : IsH 12 ⇑NBf := (hB4.mulMF hB2 :)
theorem hAB2 : IsH 6 ⇑AB2f := (isH_A1.mulMF hB2 :)
theorem hNW : IsH 12 ⇑NWf := (isH_W1.mulMF hAB2 :)

def fa : K21 := ratioMF (toH NAf hNA) Dl Dl_ne_zero
def fb : K21 := ratioMF (toH NBf hNB) Dl Dl_ne_zero
def fw : K21 := ratioMF (toH NWf hNW) Dl Dl_ne_zero

abbrev pt (τ : ℍ) : X21 := ofQuotient (Quotient.mk _ τ)

theorem fa_apply (τ : ℍ) : fa (pt τ) = ((A1 τ * B1 τ ^ 5 * (Dl τ)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [fa, ratioMF_apply, OnePoint.coe_eq_coe, div_eq_mul_inv]
  change A1 τ * ((B1 τ * B1 τ) * (B1 τ * B1 τ) * B1 τ) * _ = _
  ring

theorem fb_apply (τ : ℍ) : fb (pt τ) = ((B1 τ ^ 6 * (Dl τ)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [fb, ratioMF_apply, OnePoint.coe_eq_coe, div_eq_mul_inv]
  change ((B1 τ * B1 τ) * (B1 τ * B1 τ)) * (B1 τ * B1 τ) * _ = _
  ring

theorem fw_apply (τ : ℍ) :
    fw (pt τ) = ((W1 τ * A1 τ * B1 τ ^ 2 * (Dl τ)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [fw, ratioMF_apply, OnePoint.coe_eq_coe, div_eq_mul_inv]
  change W1 τ * (A1 τ * (B1 τ * B1 τ)) * _ = _
  ring

theorem alg_apply (c : ℂ) (z : X21) : algebraMap ℂ K21 c z = (c : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) z

/-- The field relation `λw²b⁵ = ca⁷ + 69a⁴b³ + c̄ab⁶`. -/
theorem rel_field :
    algebraMap ℂ K21 (toC (-84015792, 0)) * fw ^ 2 * fb ^ 5 =
      algebraMap ℂ K21 (toC (-12, -36)) * fa ^ 7 + algebraMap ℂ K21 69 * fa ^ 4 * fb ^ 3 +
        algebraMap ℂ K21 (toC (24, 36)) * fa * fb ^ 6 := by
  apply ext_onInterior
  intro τ
  have ha := fa_apply τ
  have hb := fb_apply τ
  have hw := fw_apply τ
  rw [MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe
      (alg_apply _ _) (MeromorphicFunction.pow_apply_of_eq_coe hw 2))
      (MeromorphicFunction.pow_apply_of_eq_coe hb 5),
    MeromorphicFunction.add_apply_of_eq_coe (MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
        (MeromorphicFunction.pow_apply_of_eq_coe ha 7))
      (MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe
        (alg_apply _ _) (MeromorphicFunction.pow_apply_of_eq_coe ha 4))
        (MeromorphicFunction.pow_apply_of_eq_coe hb 3)))
      (MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe
        (alg_apply _ _) ha) (MeromorphicFunction.pow_apply_of_eq_coe hb 6)),
    OnePoint.coe_eq_coe]
  have hr := relation_values τ
  have h69 : (69 : ℂ) = toC (69, 0) := by simp [toC_apply]
  rw [h69]
  linear_combination (A1 τ * B1 τ ^ 34 * (Dl τ)⁻¹ ^ 7) * hr

/-! ### `B⁶ ≠ 0` and `AB⁵ ∉ ℂ · B⁶` -/

theorem tab_B4 : Tab B4f (gd lB4) 113 :=
  (tab_B1.mul tab_B1 chk_B2).mul (tab_B1.mul tab_B1 chk_B2) chk_B4

theorem tab_NA : Tab NAf (wconv (gd lA) (wconv (gd lB4) (gd lB))) 113 :=
  tab_A1.mul (tab_B4.mul tab_B1 fun _ _ => rfl) fun _ _ => rfl

theorem tab_NB : Tab NBf (wconv (gd lB4) (gd lB2)) 113 :=
  tab_B4.mul (tab_B1.mul tab_B1 chk_B2) fun _ _ => rfl

theorem jets : wmul (wconv (gd lA) (wconv (gd lB4) (gd lB)) 6) (wconv (gd lB4) (gd lB2) 7) -
    wmul (wconv (gd lA) (wconv (gd lB4) (gd lB)) 7) (wconv (gd lB4) (gd lB2) 6) ≠ 0 ∧
    wconv (gd lB4) (gd lB2) 6 ≠ 0 := by
  decide +kernel

theorem toC_eq_zero {p : ℤ × ℤ} (h : toC p = 0) : p = 0 := by
  obtain ⟨a, b⟩ := p
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [toC_apply, ω] at him hre
  have hb : b = 0 := by exact_mod_cast him
  subst hb
  simp at hre
  simp [hre]

/-- Pointwise proportionality of the descended ratios gives proportional forms. -/
theorem forms_of_ratio {f g : ModularForm G1 12} (hf : IsH 12 ⇑f) (hg : IsH 12 ⇑g) (κ : ℂ)
    (h : ratioMF (toH f hf) Dl Dl_ne_zero = algebraMap ℂ K21 κ * ratioMF (toH g hg) Dl Dl_ne_zero) :
    ⇑f = ⇑(κ • g) := by
  funext τ
  have h1 := congrFun (congrArg DFunLike.coe h) (pt τ)
  rw [ratioMF_apply, MeromorphicFunction.mul_apply_of_eq_coe (alg_apply κ _)
    (ratioMF_apply _ Dl Dl_ne_zero τ), OnePoint.coe_eq_coe] at h1
  have hD := Dl_ne_zero τ
  rw [smul_apply, smul_eq_mul]
  rw [coe_toH, coe_toH] at h1
  field_simp at h1
  linear_combination h1

theorem fb_ne_zero : fb ≠ 0 := by
  intro h0
  have h' : ratioMF (toH NBf hNB) Dl Dl_ne_zero =
      algebraMap ℂ K21 0 * ratioMF (toH NBf hNB) Dl Dl_ne_zero := by
    rw [map_zero, zero_mul]; exact h0
  have hf := congrArg (fun F => Q1 F 6) (forms_of_ratio hNB hNB 0 h')
  rw [Q1_smul, zero_mul, tab_NB 6 (by norm_num)] at hf
  exact jets.2 (toC_eq_zero hf)

theorem ratio_nonconst : fa / fb ∉ Set.range (algebraMap ℂ K21) := by
  rintro ⟨κ, hκ⟩
  have h : ratioMF (toH NAf hNA) Dl Dl_ne_zero =
      algebraMap ℂ K21 κ * ratioMF (toH NBf hNB) Dl Dl_ne_zero := by
    change fa = _ * fb
    rw [hκ, div_mul_cancel₀ _ fb_ne_zero]
  have hf := forms_of_ratio hNA hNB κ h
  have h6 := congrArg (fun F => Q1 F 6) hf
  have h7 := congrArg (fun F => Q1 F 7) hf
  rw [Q1_smul, tab_NA 6 (by norm_num), tab_NB 6 (by norm_num)] at h6
  rw [Q1_smul, tab_NA 7 (by norm_num), tab_NB 7 (by norm_num)] at h7
  apply jets.1
  apply toC_eq_zero
  rw [map_sub, toC_wmul, toC_wmul, h6, h7]
  ring

theorem x_nonconst {κ : ℂ} (hκ0 : κ ≠ 0) :
    algebraMap ℂ K21 κ * fa / fb ∉ Set.range (algebraMap ℂ K21) := by
  rintro ⟨r, hr⟩
  apply ratio_nonconst
  refine ⟨r / κ, ?_⟩
  have hK : algebraMap ℂ K21 κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ0
  rw [map_div₀, hr, mul_div_assoc, mul_div_cancel_left₀ _ hK]

/-! ### The model -/

theorem toC_c_mul : toC (-12, -36) * toC (24, 36) = 1008 := by
  rw [← toC_wmul]
  simp [wmul, toC_apply]

theorem toC_c_ne : toC (-12, -36) ≠ 0 := fun h => by
  have := toC_eq_zero h
  simp [Prod.ext_iff] at this

/-- **The model on the actual curve.** -/
theorem model21 : ∃ x y : K21, x ∉ Set.range (algebraMap ℂ K21) ∧
    y ^ 2 = aeval x octPoly := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (toC (-12, -36)) (by norm_num : 0 < 3)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (toC (-84015792, 0) * κ * toC (-12, -36))
    (by norm_num : 0 < 2)
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact toC_c_ne (by rw [← hκ]; ring)
  set K := algebraMap ℂ K21 κ
  set M := algebraMap ℂ K21 μ
  set L := algebraMap ℂ K21 (toC (-84015792, 0))
  set C := algebraMap ℂ K21 (toC (-12, -36))
  set Cb := algebraMap ℂ K21 (toC (24, 36))
  have hk : K ^ 3 = C := by rw [← map_pow, hκ]
  have hm : M ^ 2 = L * K * C := by rw [← map_pow, hμ, map_mul, map_mul]
  have hcc : C * Cb = algebraMap ℂ K21 1008 := by rw [← map_mul, toC_c_mul]
  have hrel := rel_field
  have hb := fb_ne_zero
  refine ⟨K * fa / fb, M * fw / fb, ?_, ?_⟩
  · exact x_nonconst hκ0
  · simp only [octPoly, map_add, map_mul, map_pow, aeval_X, aeval_C]
    have key : M ^ 2 * fw ^ 2 * fb ^ 5 = K ^ 7 * fa ^ 7 +
        algebraMap ℂ K21 69 * K ^ 4 * fa ^ 4 * fb ^ 3 + algebraMap ℂ K21 1008 * K * fa * fb ^ 6 := by
      linear_combination fw ^ 2 * fb ^ 5 * hm + K * C * hrel -
        (fa ^ 7 * K * (K ^ 3 + C) + algebraMap ℂ K21 69 * fa ^ 4 * fb ^ 3 * K) * hk +
        K * fa * fb ^ 6 * hcc
    field_simp
    linear_combination key

end

end Paper60.L21

#print axioms Paper60.L21.rel_field
#print axioms Paper60.L21.ratio_nonconst
#print axioms Paper60.L21.model21
