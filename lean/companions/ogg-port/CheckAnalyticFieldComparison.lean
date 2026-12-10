import Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Theorems.Thm_ModularCurve_realizeOf_eq_div
import Theorems.Thm_ModularCurve_exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import CheckLevelGroup
import Theorems.Thm_ModularCurve_laurentBaseChange_qExpFunctionFieldC_eq
import Theorems.Thm_ModularCurve_jqModC_eq_qExpansion_E4_cube_div_discriminant
import Definitions.Def_ModularCurve_XH
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import Paper60.CompactCurve
import Paper60.Congruence
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import Paper60.Level63Lifts
import Paper60.Level63CuspRatios
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.FieldTheory.IntermediateField.FieldRange
import Mathlib.FieldTheory.Relrank
import Theorems.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index_of_algebraRat

set_option autoImplicit false

/-! The canonical Laurent field comparison at the width-one cusp of every intermediate modular
curve of positive level. -/

namespace Paper60.OggPort

open CongruenceSubgroup TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian UpperHalfPlane MulAction
open Matrix.ProjectiveSpecialLinearGroup OnePoint Subgroup Subgroup.CompactifiedQuotient
open scoped Manifold MatrixGroups Topology

noncomputable section

variable (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)

local notation "ΓΔ" => gammaDelta N Δ

private theorem translation_mem_group : _root_.ModularGroup.T ∈ ΓΔ := by
  apply gamma1_le_gammaDelta
  simp [Gamma1_mem]

/-- The cusp at infinity has identity scaling and width one on the intermediate curve. -/
def analyticCuspDatumInfty : (Analytic.projectiveGroup ΓΔ).CuspDatum := by
  let γ : Analytic.projectiveGroup ΓΔ :=
    ⟨sl2zToPSL2R _root_.ModularGroup.T, mem_map_of_mem _ (translation_mem_group N Δ)⟩
  have hγ : (γ : PSL(2, ℝ)) = upperRightHom 1 := by
    simpa [γ] using (UpperHalfPlane.sl2zToPSL2R_T_zpow 1)
  refine ⟨OnePoint.infty, 1, γ, 1, zero_lt_one, le_antisymm ?_ ?_, by simpa using hγ⟩
  · rw [zpowers_le, mem_stabilizer_iff, Subgroup.smul_def, hγ]
    exact upperRightHom_smul_infty 1
  · rintro ⟨_, a, ha, rfl⟩ hg
    have hc : a 1 0 = 0 :=
      (sl2zToPSL2R_smul_infty_eq_infty_iff a).mp (mem_stabilizer_iff.mp hg)
    obtain ⟨n, hn⟩ := _root_.ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    refine mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
    apply eq_of_smul_eq_smul (α := ℍ)
    intro z
    rw [Subgroup.coe_zpow, show (γ : PSL(2, ℝ)) = sl2zToPSL2R _root_.ModularGroup.T from rfl,
      ← map_zpow, UpperHalfPlane.sl2zToPSL2R_smul, UpperHalfPlane.sl2zToPSL2R_smul]
    exact (hn z).symm

/-- The analytic field embeds by the ordinary width-one Laurent expansion at infinity. -/
def analyticQExpansion : MeromorphicFunction (Analytic.Curve ΓΔ) →ₐ[ℂ] LaurentSeries ℂ :=
  laurentQExpansion (analyticCuspDatumInfty N Δ)

theorem analyticQExpansion_apply (F : MeromorphicFunction (Analytic.Curve ΓΔ)) :
    analyticQExpansion N Δ F = TauCeti.UpperHalfPlane.laurentQExpansion 1
      (fun z ↦ F.finitePart (ofQuotient (Quotient.mk _ z))) := by
  rw [analyticQExpansion, laurentQExpansion_apply]
  change TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun z ↦
    F.finitePart (ofQuotient (Quotient.mk _ ((1 : PSL(2, ℝ))⁻¹ • z)))) = _
  simp

private theorem projectiveGroup_le_levelOne :
    Analytic.projectiveGroup ΓΔ ≤ psl2zToPSL2R.range := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩

/-- The pullback of the level-one modular invariant to the compact intermediate curve. -/
def analyticJ : MeromorphicFunction (Analytic.Curve ΓΔ) :=
  compactifiedQuotientComap (projectiveGroup_le_levelOne N Δ)
    TauCeti.ModularGroup.jMeromorphicFunction

/-- The analytic and native Fourier fields use the same normalized modular invariant. -/
theorem analyticQExpansion_j : analyticQExpansion N Δ (analyticJ N Δ) = ModularCurve.jqModC ℂ := by
  have hpull := laurentQExpansion_compactifiedQuotientComap (projectiveGroup_le_levelOne N Δ)
    (D := analyticCuspDatumInfty N Δ) (E := TauCeti.ModularGroup.cuspDatumInfty)
    (d := 1) (by rfl) (by simp [analyticCuspDatumInfty]) TauCeti.ModularGroup.jMeromorphicFunction
  change analyticQExpansion N Δ (analyticJ N Δ) = _ at hpull
  rw [hpull, LaurentSeries.expand_one, AlgHom.id_apply,
    TauCeti.ModularGroup.laurentQExpansion_jMeromorphicFunction,
    ModularCurve.jqModC_eq_qExpansion_E4_cube_div_discriminant]
  have hperiod : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨1, by simp⟩
  have h₄ := ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₄ one_pos hperiod
  have hΔ : AnalyticAt ℂ (cuspFunction 1 _root_.ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos hperiod
  have hj : TauCeti.ModularForm.j =
      (_root_.ModularForm.E₄ : ℍ → ℂ) ^ 3 / (_root_.ModularForm.discriminant : ℍ → ℂ) := by
    funext z
    rfl
  rw [hj, TauCeti.UpperHalfPlane.laurentQExpansion_div
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow h₄.meromorphicAt 3) hΔ.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_pow h₄.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt h₄,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]

/-- Complex scalar extension of the native arithmetic field has the same defining level. -/
theorem complexFourierField :
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField N Δ) =
      ModularCurve.qExpFunctionFieldC ℂ ΓΔ := by
  change ModularCurve.laurentBaseChange ℂ
    (ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH N Δ)) = _
  rw [ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq, gammaH_eq_gammaDelta N Δ]

private theorem one_mem_strictPeriods_group :
    (1 : ℝ) ∈ (ΓΔ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  apply Subgroup.map_mono (gamma1_le_gammaDelta N Δ)
  exact Subgroup.mem_strictPeriods_iff.mp (TauCeti.one_mem_strictPeriods_Gamma1_map N)

private def formExpansion (f : ℍ → ℂ) : LaurentSeries ℂ :=
  ((qExpansion 1 f : PowerSeries ℂ) : LaurentSeries ℂ)

variable [NeZero N]

private theorem exists_analyticRatio {k : ℤ}
    (f g : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg₀ : formExpansion g ≠ 0) :
    ∃ R : MeromorphicFunction (Analytic.Curve ΓΔ),
      analyticQExpansion N Δ R = formExpansion f / formExpansion g ∧
      ∀ z : ℍ, g z ≠ 0 →
        R.finitePart (ofQuotient (Quotient.mk _ z)) = f z / g z := by
  -- Multiplying both forms by this factor makes them weight-zero weak forms.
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
    (ModularFormClass.analyticAt_cuspFunction_zero u one_pos (one_mem_strictPeriods_group N Δ)).meromorphicAt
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
      (ModularFormClass.analyticAt_cuspFunction_zero u one_pos (one_mem_strictPeriods_group N Δ))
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
        analyticQExpansion N Δ U = q u * q h ∧
        ∀ z : ℍ, U (ofQuotient (Quotient.mk _ z)) = ((u z * h z : ℂ) : OnePoint ℂ) := by
    obtain ⟨U, hU⟩ := Analytic.exists_meromorphicFunction_of_weakForm (hw u)
    refine ⟨U, ?_, hU⟩
    rw [analyticQExpansion_apply N Δ]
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
    apply MeromorphicFunction.finitePart_of_eq_coe
    rw [div_eq_mul_inv, MeromorphicFunction.mul_apply_of_eq_coe (hFapp z)
      (MeromorphicFunction.inv_apply_of_eq_coe (hGapp z) (mul_ne_zero hz hh₀)),
      ← div_eq_mul_inv, mul_div_mul_right _ _ hh₀]

/-- The arithmetic model’s complex Fourier field lies in the actual compact analytic field,
viewed through the normalized Laurent expansion at infinity. -/
theorem complexFourierField_le_analytic :
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField N Δ) ≤
      (analyticQExpansion N Δ).fieldRange := by
  rw [complexFourierField N Δ, ModularCurve.qExpFunctionFieldC, IntermediateField.adjoin_le_iff]
  rintro _ ⟨k, f, g, pf, pg, hf, hg, hg₀, rfl⟩
  have he (u : _root_.ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k) {p : PowerSeries ℤ}
      (hu : ModularCurve.IsIntegralQExp u p) : formExpansion u = ModularCurve.intSeriesC ℂ p := by
    unfold ModularCurve.IsIntegralQExp at hu
    rw [formExpansion, ← hu]
    rfl
  obtain ⟨R, hR, _⟩ := (exists_analyticRatio N Δ) f g (by rwa [he g hg])
  exact AlgHom.mem_fieldRange.mpr ⟨R, by rwa [he f hf, he g hg] at hR⟩

local notation "X" => Analytic.Curve ΓΔ
local notation "K" => ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField N Δ)
local notation "J" => IntermediateField.adjoin ℂ ({ModularCurve.jqModC ℂ} : Set (LaurentSeries ℂ))

private theorem analyticDegree :
    Module.finrank (IntermediateField.adjoin ℂ ({analyticJ N Δ} : Set (MeromorphicFunction X)))
      (MeromorphicFunction X) = (ΓΔ).withCenter.index := by
  let h := (ΓΔ).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have : CompactSpace X := (ΓΔ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have : CompactSpace psl2zToPSL2R.range.CompactifiedQuotient :=
    TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange.compactSpace_compactifiedQuotient
  let π := compactifiedQuotientFiniteHolomorphicMap h
  let f := compactifiedQuotientComap h
  let : Algebra _ (MeromorphicFunction X) := f.toRingHom.toAlgebra
  have hcomp : (f.comp TauCeti.ModularGroup.jRatFuncEquiv.toAlgHom).fieldRange =
      IntermediateField.adjoin ℂ {analyticJ N Δ} := by
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map]
    simp [f, analyticJ]
  have hf : (f.comp TauCeti.ModularGroup.jRatFuncEquiv.toAlgHom).fieldRange = f.fieldRange := by
    ext x
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    refine ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact ⟨TauCeti.ModularGroup.jRatFuncEquiv.symm y, by simp⟩
  rw [← hcomp, hf, f.finrank_fieldRange (fun _ => rfl)]
  exact (Paper60.finrank_meromorphicFunction_eq_degree π rfl).trans
    (ΓΔ).degree_compactifiedQuotientMap_map_sl2zToPSL2R

private theorem analyticRelDegree :
    (J).relfinrank (analyticQExpansion N Δ).fieldRange = (ΓΔ).withCenter.index := by
  have hj : (IntermediateField.adjoin ℂ {analyticJ N Δ}).map (analyticQExpansion N Δ) = J := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, analyticQExpansion_j N Δ]
  rw [← hj, AlgHom.fieldRange_eq_map, IntermediateField.relfinrank_map_map,
    IntermediateField.relfinrank_top_right]
  exact (analyticDegree N Δ)

omit [NeZero N] in
theorem j_mem_complexFourierField : ModularCurve.jqModC ℂ ∈ K := by
  rw [complexFourierField N Δ, ModularCurve.qExpFunctionFieldC]
  exact IntermediateField.subset_adjoin ℂ _ (ModularCurve.jqModC_mem_intFormRatiosC ℂ ΓΔ)

private theorem nativeRelDegree : (J).relfinrank K = (ΓΔ).withCenter.index := by
  let j : K := ⟨ModularCurve.jqModC ℂ, (j_mem_complexFourierField N Δ)⟩
  have hj : (IntermediateField.adjoin ℂ {j}).map (IntermediateField.val K) = J := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have htop : (⊤ : IntermediateField ℂ K).map (IntermediateField.val K) = K := by
    rw [← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  have hmap := IntermediateField.relfinrank_map_map (IntermediateField.adjoin ℂ {j})
    (⊤ : IntermediateField ℂ K) (IntermediateField.val K)
  rw [hj, htop, IntermediateField.relfinrank_top_right] at hmap
  rw [hmap]
  have hd := ModularCurve.finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index_of_algebraRat
    ℂ N Δ j rfl
  exact hd.trans (by rw [gammaH_eq_gammaDelta N Δ, Subgroup.withCenter,
    Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one])

/-- The arithmetic and analytic complex function fields have the same image in Laurent series
at the width-one cusp of the intermediate curve. -/
theorem analyticQExpansion_fieldRange : (analyticQExpansion N Δ).fieldRange = K := by
  have hJK : J ≤ K := IntermediateField.adjoin_simple_le_iff.mpr (j_mem_complexFourierField N Δ)
  have hrel := IntermediateField.relfinrank_mul_relfinrank hJK (complexFourierField_le_analytic N Δ)
  rw [nativeRelDegree N Δ, analyticRelDegree N Δ] at hrel
  have hpos : 0 < (ΓΔ).withCenter.index := Nat.pos_of_ne_zero (ΓΔ).withCenter.index_ne_zero
  have h1 : (K).relfinrank (analyticQExpansion N Δ).fieldRange = 1 :=
    Nat.eq_of_mul_eq_mul_left hpos (hrel.trans (Nat.mul_one _).symm)
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp h1) (complexFourierField_le_analytic N Δ)

/-- The compact analytic function field of XΔ(N) is the complex base change of the FLT Fourier
field, with the comparison characterized by Laurent expansion at infinity. -/
def analyticFourierEquiv : MeromorphicFunction X ≃ₐ[ℂ] K :=
  (analyticQExpansion N Δ).equivFieldRange.trans (IntermediateField.equivOfEq (analyticQExpansion_fieldRange N Δ))

/-- The native realization and the pullback of a compact analytic function agree as germs on
punctured neighborhoods throughout the upper half-plane if their Fourier expansions agree. -/
theorem realizeOf_eventuallyEq_analytic
    (F : MeromorphicFunction X)
    (x : K)
    (hx : analyticQExpansion N Δ F = (x : LaurentSeries ℂ)) (τ : ℍ) :
    (fun z : ℂ ↦ F.finitePart (ofQuotient (Quotient.mk _ (ofComplex z)))) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ ↦ ModularCurve.realizeOf (CohCarrier.GammaH N Δ) x (ofComplex z) := by
  have hm : (x : LaurentSeries ℂ) ∈
      ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ ΓΔ) := by
    rw [← gammaH_eq_gammaDelta N Δ]
    exact x.2
  obtain ⟨k, f, g, hg, hfg⟩ := ModularCurve.exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC
    ΓΔ (translation_mem_group N Δ) (x : LaurentSeries ℂ) hm
  have hg₀ : formExpansion g ≠ 0 := by
    intro h
    apply hg
    rw [← _root_.ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods_group N Δ)]
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) (h.trans (map_zero _).symm)
  obtain ⟨R, hR, hRapp⟩ := (exists_analyticRatio N Δ) f g hg₀
  have he : R = F := by
    apply laurentQExpansion_injective (analyticCuspDatumInfty N Δ)
    change analyticQExpansion N Δ R = analyticQExpansion N Δ F
    rw [hR, hx]
    exact (div_eq_iff hg₀).mpr hfg.symm
  subst R
  have hgne : ∀ᶠ w in 𝓝[≠] τ, g w ≠ 0 := by
    by_contra hcon
    have hfr : ∃ᶠ w in 𝓝[≠] τ, (g : ℍ → ℂ) w = 0 := by
      simpa [Filter.not_eventually] using hcon
    have hgzero : (g : ℍ → ℂ) = 0 :=
      UpperHalfPlane.eq_zero_of_frequently (ModularFormClass.holo g) hfr
    exact hg (DFunLike.coe_injective (by simpa using hgzero))
  have hmap : Filter.map ((↑) : ℍ → ℂ) (𝓝[≠] τ) = 𝓝[≠] (τ : ℂ) := by
    have h := isOpenEmbedding_coe.map_nhdsWithin_preimage_eq ({(τ : ℂ)}ᶜ) τ
    have hpre : ((↑) : ℍ → ℂ) ⁻¹' ({(τ : ℂ)}ᶜ : Set ℂ) = ({τ}ᶜ : Set ℍ) := by
      ext w
      simp
    rwa [hpre] at h
  rw [← hmap]
  apply Filter.eventually_map.mpr
  filter_upwards [hgne] with w hw
  rw [ofComplex_apply, hRapp w hw, gammaH_eq_gammaDelta N Δ,
    ModularCurve.realizeOf_eq_div ΓΔ (translation_mem_group N Δ) f g x hfg w hw]

/-- The analytic order and the native order agree after multiplying by their respective
ramification factors. -/
theorem analyticOrder_mul_stabilizer_eq_nativeOrder_mul_ramification
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH N Δ)
      (ModularCurve.xHFunctionField N Δ))
    (F : MeromorphicFunction X)
    (x : K)
    (hx : analyticQExpansion N Δ F = (x : LaurentSeries ℂ)) (hx₀ : x ≠ 0) (τ : ℍ) :
    (Nat.card (stabilizer (Analytic.projectiveGroup ΓΔ) τ) : WithTop ℤ) *
      MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ)) F =
        (((D.ramification τ : ℤ) * (D.pt τ).ord x : ℤ) : WithTop ℤ) := by
  rw [MeromorphicFunction.order_apply, ← meromorphicOrderAt_comp_ofQuotient_mk,
    TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex]
  exact (_root_.meromorphicOrderAt_congr ((realizeOf_eventuallyEq_analytic N Δ) F x hx τ)).trans
    (D.meromorphicOrderAt_realizeOf τ x hx₀)

local instance : CompactSpace (Analytic.Curve ΓΔ) :=
  (ΓΔ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The native valuation subring at an interior point agrees with the valuation subring of
the compact analytic curve under the normalized Laurent expansion. -/
theorem mem_nativePlace_iff_mem_analyticPlace
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH N Δ)
      (ModularCurve.xHFunctionField N Δ))
    (F : MeromorphicFunction X)
    (x : K)
    (hx : analyticQExpansion N Δ F = (x : LaurentSeries ℂ)) (τ : ℍ) :
    x ∈ (D.pt τ).toValuationSubring ↔
      F ∈ (MeromorphicFunction.place (ofQuotient (Quotient.mk _ τ))).integers := by
  by_cases hx₀ : x = 0
  · have hF : F = 0 := (analyticQExpansion N Δ).injective (by simpa [hx₀] using hx)
    subst x
    subst F
    exact iff_of_true (zero_mem _) (zero_mem _)
  have hF : F ≠ 0 := by
    rintro rfl
    apply hx₀
    apply Subtype.ext
    simpa using hx.symm
  rw [AlgebraicCurve.Place.mem_iff_adicValuation_le_one, AlgebraicCurve.Place.adicValuation_le_one_iff,
    or_iff_right hx₀, TauCeti.Place.mem_integers_iff_ord_nonneg]
  have h := (analyticOrder_mul_stabilizer_eq_nativeOrder_mul_ramification N Δ) D F x hx hx₀ τ
  rw [← MeromorphicFunction.coe_ord_place _ hF, ← WithTop.coe_natCast,
    ← WithTop.coe_mul, WithTop.coe_inj] at h
  have : Finite (stabilizer (Analytic.projectiveGroup ΓΔ) τ) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer τ).to_subtype
  have hm : 0 < (Nat.card (stabilizer (Analytic.projectiveGroup ΓΔ) τ) : ℤ) :=
    Int.natCast_pos.mpr Nat.card_pos
  have hD : 0 < (D.ramification τ : ℤ) := Int.natCast_pos.mpr (D.ramification_pos τ)
  exact (mul_nonneg_iff_of_pos_left hD).symm.trans
    ((congrArg (fun n : ℤ ↦ 0 ≤ n) h.symm).to_iff.trans (mul_nonneg_iff_of_pos_left hm))

/-- At every interior orbit, the native dictionary and the canonical Fourier equivalence
identify the same valuation subring. -/
theorem analyticFourierEquiv_mem_nativePlace_iff
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH N Δ)
      (ModularCurve.xHFunctionField N Δ)) (F : MeromorphicFunction X) (τ : ℍ) :
    analyticFourierEquiv N Δ F ∈ (D.pt τ).toValuationSubring ↔
      F ∈ (MeromorphicFunction.place (ofQuotient (Quotient.mk _ τ))).integers :=
  mem_nativePlace_iff_mem_analyticPlace N Δ D F (analyticFourierEquiv N Δ F) rfl τ

#print axioms analyticQExpansion_fieldRange
#print axioms analyticFourierEquiv
#print axioms analyticFourierEquiv_mem_nativePlace_iff

end
end Paper60.OggPort
