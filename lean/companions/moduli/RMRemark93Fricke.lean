import RMRemark93Cusp
import CheckAnalyticFieldComparison
import CheckDiamondDescent
import Paper60.Yang37FibreFricke

/-! # Remark 9.3: the Fricke intertwiner descends the analytic Fricke involution

`fricke_descends`: the slash-characterized Fricke automorphism `w` of the arithmetic Fourier field
(`exists_fricke_intertwines_cyclotomicDiamondGalois`) satisfies
`AnalyticAutDescends 37 Δ₃₇ ι (Yang37.frickeAut Δ₃₇) w`. Consequently
`w • zeroPlace x` is the place of the analytic cusp `x` itself (`arithmeticPoint_w_zeroPlace`), and
the marked statement takes the paper's form (`remark93_marked_cusps`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.RMRemark93Fricke

open CongruenceSubgroup TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian UpperHalfPlane MulAction
open Matrix.ProjectiveSpecialLinearGroup OnePoint Subgroup Subgroup.CompactifiedQuotient
open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.OggHecke
open scoped Manifold MatrixGroups Topology ModularForm Pointwise

noncomputable section

local notation "ΓΔ" => gammaDelta 37 delta37
local notation "Qb" => AlgebraicClosure ℚ

/-! ### Copies of private lemmas of `CheckAnalyticFieldComparison` -/

theorem one_mem_strictPeriods_group :
    (1 : ℝ) ∈ (ΓΔ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  apply Subgroup.map_mono (gamma1_le_gammaDelta 37 delta37)
  exact Subgroup.mem_strictPeriods_iff.mp (TauCeti.one_mem_strictPeriods_Gamma1_map 37)

theorem translation_mem_group : _root_.ModularGroup.T ∈ ΓΔ := by
  apply gamma1_le_gammaDelta
  simp [Gamma1_mem]

/-- Width-one expansion of a function on `ℍ` as a Laurent series. -/
def formExpansion (f : ℍ → ℂ) : LaurentSeries ℂ :=
  ((qExpansion 1 f : PowerSeries ℂ) : LaurentSeries ℂ)

/-- Analytic ratio of two modular forms (copy of the private `exists_analyticRatio`, with the
values recorded in `OnePoint ℂ`). -/
theorem exists_analyticRatio {k : ℤ}
    (f g : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg₀ : formExpansion g ≠ 0) :
    ∃ R : MeromorphicFunction (Analytic.Curve ΓΔ),
      analyticQExpansion 37 delta37 R = formExpansion f / formExpansion g ∧
      ∀ z : ℍ, g z ≠ 0 →
        R (ofQuotient (Quotient.mk _ z)) = ((f z / g z : ℂ) : OnePoint ℂ) := by
  let h : ℍ → ℂ := (g : ℍ → ℂ) ^ 11 * (_root_.ModularForm.discriminant : ℍ → ℂ) ^ (-k)
  have hd : IsWeakForm ΓΔ (12 * -k) ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ (-k)) :=
    (TauCeti.isWeakForm_discriminant_zpow (-k)).mono le_top
  have hw (u : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) :
      IsWeakForm ΓΔ 0 ((u : ℍ → ℂ) * h) := by
    change IsWeakForm ΓΔ 0 ((u : ℍ → ℂ) * ((g : ℍ → ℂ) ^ 11 * _))
    have he : k + ((11 : ℤ) * k + 12 * -k) = 0 := by ring
    rw [← he]
    exact (ModularFormClass.isWeakForm (Γ := ΓΔ) u).mul
      (((ModularFormClass.isWeakForm (Γ := ΓΔ) g).pow 11).mul hd)
  let q := TauCeti.UpperHalfPlane.laurentQExpansion 1
  have hfg (u : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) :=
    (ModularFormClass.analyticAt_cuspFunction_zero u one_pos one_mem_strictPeriods_group).meromorphicAt
  have hΔ : AnalyticAt ℂ (cuspFunction 1 _root_.ModularForm.discriminant) 0 := by
    have hp : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := by
      rw [Subgroup.strictPeriods_SL2Z]
      exact ⟨1, by simp⟩
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos hp
  have hΔpow (n : ℤ) : _root_.MeromorphicAt
      (cuspFunction 1 ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ n)) 0 := by
    cases n with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔ.meromorphicAt n)
    | negSucc n =>
      rw [zpow_negSucc]
      exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔ.meromorphicAt _)
  have hh : _root_.MeromorphicAt (cuspFunction 1 h) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow (hfg g) 11)
      (hΔpow (-k))
  have hq (u : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) :
      q u = formExpansion u :=
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt
      (ModularFormClass.analyticAt_cuspFunction_zero u one_pos one_mem_strictPeriods_group)
  have hqΔ : q _root_.ModularForm.discriminant ≠ 0 := by
    intro hz
    have hc := congrArg (fun x : LaurentSeries ℂ ↦ x.coeff 1) hz
    change (TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.discriminant).coeff 1 = _ at hc
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ] at hc
    apply one_ne_zero (α := ℂ)
    simpa only [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
      _root_.ModularForm.discriminant_qExpansion_coeff_one, HahnSeries.coeff_zero] using hc
  have hqg : q g ≠ 0 := by
    rwa [hq g]
  have hqh : q h ≠ 0 := by
    change TauCeti.UpperHalfPlane.laurentQExpansion 1 (_ * _) ≠ 0
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow (hfg g) 11)
      (hΔpow (-k)),
      TauCeti.UpperHalfPlane.laurentQExpansion_pow (hfg g),
      TauCeti.UpperHalfPlane.laurentQExpansion_zpow hΔ.meromorphicAt]
    exact mul_ne_zero (pow_ne_zero _ hqg) (zpow_ne_zero _ hqΔ)
  have hdesc (u : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) :
      ∃ U : MeromorphicFunction (Analytic.Curve ΓΔ),
        analyticQExpansion 37 delta37 U = q u * q h ∧
        ∀ z : ℍ, U (ofQuotient (Quotient.mk _ z)) = ((u z * h z : ℂ) : OnePoint ℂ) := by
    obtain ⟨U, hU⟩ := Analytic.exists_meromorphicFunction_of_weakForm (hw u)
    refine ⟨U, ?_, hU⟩
    rw [analyticQExpansion_apply 37 delta37]
    have he : (fun z : ℍ ↦ U.finitePart (ofQuotient (Quotient.mk _ z))) = (u : ℍ → ℂ) * h :=
      funext fun z ↦ MeromorphicFunction.finitePart_of_eq_coe (hU z)
    rw [he, TauCeti.UpperHalfPlane.laurentQExpansion_mul (hfg u) hh]
  obtain ⟨F, hF, hFapp⟩ := hdesc f
  obtain ⟨G, hG, hGapp⟩ := hdesc g
  refine ⟨F / G, ?_, ?_⟩
  · rw [map_div₀, hF, hG, mul_div_mul_right _ _ hqh, hq f, hq g]
  · intro z hz
    have hh₀ : h z ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz) (zpow_ne_zero _ (_root_.ModularForm.discriminant_ne_zero z))
    rw [div_eq_mul_inv, MeromorphicFunction.mul_apply_of_eq_coe (hFapp z)
      (MeromorphicFunction.inv_apply_of_eq_coe (hGapp z) (mul_ne_zero hz hh₀)),
      ← div_eq_mul_inv, mul_div_mul_right _ _ hh₀]

/-! ### The Fricke matrix `W = (0 -1; 37 0)` -/

local notation "W" => Paper60.RMRemark93Marked.W37

theorem coe_W : ((W : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 37, 0] := by
  rw [Paper60.RMRemark93Marked.coe_W37]
  norm_num

theorem det_W_pos : 0 < (Matrix.GeneralLinearGroup.det W : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_W, Matrix.det_fin_two_of]
  norm_num

theorem σ_W (z : ℂ) : σ W z = z := by
  have h : 0 < (W : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [coe_W, Matrix.det_fin_two_of]; norm_num
  simp [σ, h]

/-- `W` and the normalized Fricke element act in the same way on `ℍ`. -/
theorem W_smul (z : ℍ) : W • z = Yang37.frickeP • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul, σ_W]
  change _ = ((Yang37.frickeSL • z : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : Real.sqrt 37 ≠ 0 := by positivity
  have hs2 : (Real.sqrt 37 : ℂ) * Real.sqrt 37 = 37 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, coe_W, Yang37.frickeSL]
  simp
  field_simp
  have hs2' : (Real.sqrt 37 : ℂ) ^ 2 = 37 := by rw [sq, hs2]
  linear_combination (-1 : ℂ) * hs2'

theorem frickeAut_ofQuotient (z : ℍ) :
    Yang37.frickeAut delta37 (ofQuotient (Quotient.mk _ z)) =
      ofQuotient (Quotient.mk _ (W • z)) := by
  rw [W_smul]
  change Subgroup.compactifiedQuotientConj _ (ofQuotient (Quotient.mk _ z)) = _
  rw [Subgroup.compactifiedQuotientConj_ofQuotient]
  rfl

/-! ### Slashing by `W` -/

/-- The integral matrix `W T W⁻¹ = (1 0; -37 1)`. -/
def γT : SL(2, ℤ) := ⟨!![1, 0; -37, 1], by norm_num [Matrix.det_fin_two]⟩

theorem γT_mem : γT ∈ ΓΔ := by
  rw [mem_gammaDelta_entries_iff]
  refine ⟨by decide, 1, one_mem _, ?_⟩
  simp [γT]

theorem conj_T : Matrix.SpecialLinearGroup.mapGL ℝ γT = W * Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) * W⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_W]
  fin_cases i <;> fin_cases j <;>
    simp [γT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.upperRightHom]

theorem one_mem_strictPeriods_conj :
    (1 : ℝ) ∈ (ConjAct.toConjAct W⁻¹ • (ΓΔ : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  rw [ConjAct.smul_def, map_inv, inv_inv, ConjAct.ofConjAct_toConjAct]
  simp only [inv_inv]
  rw [← conj_T]
  exact Subgroup.mem_map.mpr ⟨γT, γT_mem, rfl⟩

variable {k : ℤ}

theorem analyticAt_slash (f : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) :
    AnalyticAt ℂ (cuspFunction 1 (⇑f ∣[k] W)) 0 := by
  rw [← ModularForm.coe_translate]
  exact ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_conj

theorem slash_ne_zero (g : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) (hg : g ≠ 0) :
    ModularForm.translate g W ≠ 0 := by
  intro h0
  apply hg
  have h1 : ⇑g ∣[k] W = 0 := by
    rw [← ModularForm.coe_translate, h0]
    rfl
  have h2 : (⇑g : ℍ → ℂ) = 0 := by
    have : (⇑g ∣[k] W) ∣[k] W⁻¹ = ⇑g := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [← this, h1, SlashAction.zero_slash]
  ext z
  exact congrFun h2 z

theorem qExpansion_slash_ne_zero (g : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : g ≠ 0) : qExpansion 1 (⇑g ∣[k] W) ≠ 0 := by
  rw [← ModularForm.coe_translate]
  exact (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_conj _).not.mpr
    (slash_ne_zero g hg)

theorem eventually_slash_ne_zero (g : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : g ≠ 0) : ∀ᶠ z in atImInfty, (⇑g ∣[k] W) z ≠ 0 := by
  have hA := analyticAt_slash g
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · exfalso
    apply qExpansion_slash_ne_zero g hg
    have h0' : cuspFunction 1 (⇑g ∣[k] W) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := h0
    ext m
    rw [qExpansion_coeff, h0'.iteratedDeriv_eq]
    simp
  · have ht : Filter.Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) atImInfty (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty one_pos,
        Filter.Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
    refine (ht.eventually h1).mono fun τ hτ ↦ ?_
    have he := SlashInvariantFormClass.eq_cuspFunction (ModularForm.translate g W) τ
      one_mem_strictPeriods_conj one_ne_zero
    rw [ModularForm.coe_translate] at he
    rwa [he] at hτ

theorem slash_ratio (f g : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) (z : ℍ)
    (hz : (⇑g ∣[k] W) z ≠ 0) :
    g (W • z) ≠ 0 ∧ (⇑f ∣[k] W) z / (⇑g ∣[k] W) z = f (W • z) / g (W • z) := by
  simp only [ModularForm.slash_def, σ_W] at hz ⊢
  have hc : (↑|(↑(Matrix.GeneralLinearGroup.det W) : ℝ)| : ℂ) ^ (k - 1) * denom W ↑z ^ (-k) ≠ 0 := by
    intro h0
    apply hz
    rw [mul_assoc, h0, mul_zero]
  refine ⟨fun h0 => hz (by rw [h0, zero_mul, zero_mul]), ?_⟩
  rw [mul_assoc, mul_assoc, mul_div_mul_right _ _ hc]

/-! ### Descent of the analytic Fricke involution -/

variable (ι : Qb →ₐ[ℚ] ℂ)

/-- **The slash-characterized Fricke automorphism descends the analytic Fricke involution.** -/
theorem fricke_descends (w : xHFunctionFieldBar 37 delta37 ≃ₐ[Qb] xHFunctionFieldBar 37 delta37)
    (hw : ∀ (x : xHFunctionFieldBar 37 delta37) (k : ℤ)
          (f g : _root_.ModularForm (CohCarrier.GammaH 37 delta37 : Subgroup (GL (Fin 2) ℝ)) k),
          coeffMap ι.toRingHom (x : LaurentSeries Qb) *
              HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 ⇑g) =
            HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 ⇑f) →
          coeffMap ι.toRingHom (w x : LaurentSeries Qb) *
              HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 (⇑g ∣[k] W)) =
            HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 (⇑f ∣[k] W))) :
    AnalyticAutDescends 37 delta37 ι (Yang37.frickeAut delta37) w := by
  rw [gammaH_eq_gammaDelta] at hw
  intro x
  set y := complexFourierEmbedding ι (xHFunctionField 37 delta37) x with hy
  have hm : (y : LaurentSeries ℂ) ∈
      ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ ΓΔ) := by
    rw [← gammaH_eq_gammaDelta]
    exact y.2
  obtain ⟨k, f, g, hg, hfg⟩ :=
    ModularCurve.exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC
      ΓΔ translation_mem_group (y : LaurentSeries ℂ) hm
  have hwx := hw x k f g hfg
  have hg₀ : formExpansion g ≠ 0 := by
    intro h
    apply hg
    rw [← _root_.ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_group]
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) (h.trans (map_zero _).symm)
  set R := (analyticFourierEquiv 37 delta37).symm y with hRdef
  have hR : analyticQExpansion 37 delta37 R = y :=
    congrArg Subtype.val ((analyticFourierEquiv 37 delta37).apply_symm_apply y)
  obtain ⟨R', hR', hR'app⟩ := exists_analyticRatio f g hg₀
  have hRR : R' = R := by
    apply laurentQExpansion_injective (analyticCuspDatumInfty 37 delta37)
    change analyticQExpansion 37 delta37 R' = analyticQExpansion 37 delta37 R
    rw [hR', hR]
    exact (div_eq_iff hg₀).mpr hfg.symm
  have hQ := qExpansion_slash_ne_zero g (by
    rintro rfl
    exact hg rfl)
  have hgne : g ≠ 0 := hg
  apply Subtype.ext
  change coeffMap ι.toRingHom (w x : LaurentSeries Qb) =
    analyticQExpansion 37 delta37
      (MeromorphicFunction.comapAlgEquiv (Yang37.frickeAut delta37) R)
  rw [analyticQExpansion_apply, ← hRR]
  have hev : (fun z : ℍ ↦ (MeromorphicFunction.comapAlgEquiv (Yang37.frickeAut delta37) R').finitePart
      (ofQuotient (Quotient.mk _ z))) =ᶠ[atImInfty] ((⇑f ∣[k] W) / (⇑g ∣[k] W)) := by
    filter_upwards [eventually_slash_ne_zero g hgne] with z hz
    obtain ⟨hgW, hratio⟩ := slash_ratio f g z hz
    apply MeromorphicFunction.finitePart_of_eq_coe
    rw [MeromorphicFunction.comapAlgEquiv_apply, frickeAut_ofQuotient, hR'app _ hgW, Pi.div_apply,
      hratio]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hev,
    TauCeti.UpperHalfPlane.laurentQExpansion_div (analyticAt_slash f).meromorphicAt
      (analyticAt_slash g).meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt (analyticAt_slash f),
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt (analyticAt_slash g)]
  have hQ' : HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 (⇑g ∣[k] W)) ≠ 0 := by
    intro h0
    exact hQ (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) (h0.trans (map_zero _).symm))
  exact (eq_div_iff hQ').mpr hwx

/-! ### Places of the cusps -/

local notation "Fa" => xHFunctionFieldBar 37 delta37

/-- Generalization of `arithmeticPoint_diamond` to any descending pair. -/
theorem arithmeticPoint_smul_of_descends {u : Analytic.Aut ΓΔ} {a : Fa ≃ₐ[Qb] Fa}
    (h : AnalyticAutDescends 37 delta37 ι u a⁻¹) (v : AlgebraicCurve.Place Qb Fa) :
    arithmeticPoint 37 delta37 ι (SemilinearAut.ofAlgAut a • v) =
      u (arithmeticPoint 37 delta37 ι v) := by
  apply (arithmeticPoint_iff 37 delta37 ι _ _).mpr
  intro f
  have he : fourierMeromorphic 37 delta37 ι (a⁻¹ f) =
      MeromorphicFunction.comapAlgEquiv u (fourierMeromorphic 37 delta37 ι f) :=
    (analyticFourierEquiv 37 delta37).symm_apply_eq.mpr (h f)
  rw [SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, SemilinearAut.ofAlgAut_smul]
  rw [(arithmeticPoint_iff 37 delta37 ι v _).mp rfl (a⁻¹ f), he,
    MeromorphicFunction.comapAlgEquiv_apply]

/-- **`w • zeroPlace x` is the place of the analytic cusp `x`.** -/
theorem arithmeticPoint_w_zeroPlace (w : Fa ≃ₐ[Qb] Fa)
    (hd : AnalyticAutDescends 37 delta37 ι (Yang37.frickeAut delta37) w) (x : Cusps37.ZeroFibre) :
    arithmeticPoint 37 delta37 ι (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x) = x.val := by
  rw [arithmeticPoint_smul_of_descends ι (analyticAutDescends_symm 37 delta37 ι hd),
    Cusps37.zeroPlace_spec, Diffeomorph.symm_apply_apply]

/-- The arithmetic place of the cusp `0` of `X₀(37)`. -/
def zeroBase : AlgebraicCurve.Place Qb (xHFunctionFieldBar 37 ⊤) :=
  cuspPlace 37 ⊤ ι ((gammaDelta 37 ⊤).cuspOrbitOfSL2Z (Yang37.baseMatrix .zero))

theorem arithmeticPoint_zeroBase :
    arithmeticPoint 37 ⊤ ι (zeroBase ι) = Yang37.baseCusp ⊤ .zero :=
  arithmeticPoint_cuspPlace _ _ _ _

/-- **Remark 9.3 on the marked model, in the paper's form.** Let `w` be the Fricke intertwiner of
the coefficient and the twisted (marked) Galois actions. For distinct cusps `x = 0ᵢ`, `y = 0ⱼ` of
`X_{Δ₃₇}(37)` above the cusp `0` of `X₀(37)`, the places `P, Q` of `F_Δ` at `x` and `y` (namely
`w • zeroPlace x`, `w • zeroPlace y`) are poles of `j` lying above the cusp `0` of `X₀(37)`, are
rational for the marked structure (fixed by every `cyclotomicDiamondGalois 37 Δ₃₇ κ s`), and the class
of `(0ᵢ) - (0ⱼ) = P - Q` is rational for the marked structure and has order `21`. -/
theorem remark93_marked_cusps (κ : CyclotomicField 37 ℚ →ₐ[ℚ] Qb)
    (x y : Cusps37.ZeroFibre) (hne : x ≠ y) :
    ∃ w : Fa ≃ₐ[Qb] Fa,
      (∀ (s : Qb ≃ₐ[ℚ] Qb) (f : Fa),
        w (arithmeticGalois (xHFunctionField 37 delta37) s • f) =
          cyclotomicDiamondGalois 37 delta37 κ s • w f) ∧
      AnalyticAutDescends 37 delta37 ι (Yang37.frickeAut delta37) w ∧
      ∃ P Q : AlgebraicCurve.Place Qb Fa,
        P = SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x ∧
        Q = SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι y ∧
        arithmeticPoint 37 delta37 ι P = x.val ∧ arithmeticPoint 37 delta37 ι Q = y.val ∧
        Cusps37.Above P (zeroBase ι) ∧ Cusps37.Above Q (zeroBase ι) ∧
        IsArithmeticCusp 37 delta37 P ∧ IsArithmeticCusp 37 delta37 Q ∧ P ≠ Q ∧
        (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s • P = P) ∧
        (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s • Q = Q) ∧
        (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s •
          (Pic0.mk (arithmeticDifference 37 delta37 P Q) : JH 37 delta37) =
            Pic0.mk (arithmeticDifference 37 delta37 P Q)) ∧
        addOrderOf (Pic0.mk (arithmeticDifference 37 delta37 P Q) : JH 37 delta37) = 21 := by
  obtain ⟨w, hw1, hw⟩ :=
    exists_fricke_intertwines_cyclotomicDiamondGalois 37 delta37 κ ι
      Paper60.RMRemark93Marked.W37 Paper60.RMRemark93Marked.coe_W37
  have hd := fricke_descends ι w hw1
  have hsl (s : Qb ≃ₐ[ℚ] Qb) :
      cyclotomicDiamondGalois 37 delta37 κ s * SemilinearAut.ofAlgAut w =
        SemilinearAut.ofAlgAut w * arithmeticGalois (xHFunctionField 37 delta37) s := by
    apply Paper60.RMRemark93Marked.semilinear_ext
    intro f
    rw [mul_smul, mul_smul]
    change cyclotomicDiamondGalois 37 delta37 κ s • w f =
      w (arithmeticGalois (xHFunctionField 37 delta37) s • f)
    exact (hw s f).symm
  have hfix (z : Cusps37.ZeroFibre) (s : Qb ≃ₐ[ℚ] Qb) :
      cyclotomicDiamondGalois 37 delta37 κ s • (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι z) =
        SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι z := by
    rw [← mul_smul, hsl, mul_smul, Cusps37.zeroPlace_fixed]
  have hpt := arithmeticPoint_w_zeroPlace ι w hd
  have habove (z : Cusps37.ZeroFibre) :
      Cusps37.Above (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι z) (zeroBase ι) := by
    rw [Cusps37.above_iff ι, hpt, arithmeticPoint_zeroBase]
    exact z.2
  have hcusp (z : Cusps37.ZeroFibre) :
      IsArithmeticCusp 37 delta37 (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι z) := by
    obtain ⟨i, hi⟩ : ∃ i : Yang37.I, z.val = Yang37.downstairs .zero i := by
      rcases (Yang37.downstairs_fibre .zero z.val).mp z.2 with h | h | h <;> exact ⟨_, h⟩
    exact (isArithmeticCusp_iff 37 delta37 ι _).mpr ⟨_, (hpt z).trans hi⟩
  have hPQ : SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x ≠
      SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι y := by
    intro h
    apply hne
    apply Subtype.ext
    rw [← hpt x, ← hpt y, h]
  refine ⟨w, hw, hd, _, _, rfl, rfl, hpt x, hpt y, habove x, habove y, hcusp x, hcusp y, hPQ,
    hfix x, hfix y, ?_, ?_⟩
  · intro s
    rw [SemilinearAut.pic0_smul_mk]
    apply congrArg Pic0.mk
    apply Subtype.ext
    rw [SemilinearAut.coe_degZeroSMulHom]
    change cyclotomicDiamondGalois 37 delta37 κ s •
        (Finsupp.single (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x) (1 : ℤ) -
          Finsupp.single (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι y) 1) = _
    rw [smul_sub, SemilinearAut.smul_single, SemilinearAut.smul_single, hfix, hfix]
    rfl
  · exact Cusps37.remark93 (zeroBase ι)
      ((isArithmeticCusp_iff 37 ⊤ ι _).mpr ⟨_, arithmeticPoint_zeroBase ι⟩)
      _ _ (habove x) (habove y) hPQ

end

end Paper60.RMRemark93Fricke

#print axioms Paper60.RMRemark93Fricke.exists_analyticRatio
#print axioms Paper60.RMRemark93Fricke.W_smul
#print axioms Paper60.RMRemark93Fricke.eventually_slash_ne_zero
#print axioms Paper60.RMRemark93Fricke.fricke_descends
#print axioms Paper60.RMRemark93Fricke.arithmeticPoint_w_zeroPlace
#print axioms Paper60.RMRemark93Fricke.remark93_marked_cusps
