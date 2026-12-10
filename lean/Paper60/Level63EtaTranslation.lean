import Paper60.Level63EtaForms
import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-! Translations by thirds act on the weight-two cusp forms of the level-63
intermediate curve. Fourier inversion gives cusp forms supported in a chosen
residue class modulo three. -/

namespace Paper60.Level63

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane TauCeti ZMod
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups ModularForm Pointwise UpperHalfPlane

noncomputable section

/-- The arithmetic group used for the level-63 cusp forms. -/
abbrev etaLevel63 : Subgroup (GL (Fin 2) ℝ) :=
  (gammaDelta 63 delta63).map (mapGL ℝ)

private theorem lower_right_sq_mod_three (g : SL(2, ℤ)) (hg : g ∈ Gamma0 63) :
    (g 1 1 : ZMod 3) ^ 2 = 1 := by
  let u := ZMod.unitsMap (by decide : 3 ∣ 63) (gamma0UnitMap 63 ⟨g, hg⟩)
  have he : (u : ZMod 3) = (g 1 1 : ZMod 3) := by
    simp [u, ZMod.unitsMap]
  rw [← he]
  exact (show ∀ x : (ZMod 3)ˣ, (x : ZMod 3) ^ 2 = 1 by decide) u

/-- Conjugating level 63 by the translation by an integer multiple of one third
contains the original level. The lower-right entry is preserved modulo the conductor 21. -/
theorem etaLevel63_le_conj_third (a : ℤ) :
    etaLevel63 ≤ ConjAct.toConjAct (upperRightHom ((a : ℝ) / 3))⁻¹ • etaLevel63 := by
  rintro _ ⟨g, hg, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨hg0, u, hu, he⟩ := mem_gammaDelta_iff.mp hg
  have hc : (63 : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg0)
  obtain ⟨c, hc⟩ := hc
  have hc3 : g 1 0 = (3 : ℕ) * (3 : ℕ) * (7 * c) := by
    norm_num
    linarith
  obtain ⟨g', _, hC, hD, hmul⟩ :=
    TauCeti.exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom
      (M := 3) g (a := a) (a' := a) hc3 (by rw [lower_right_sq_mod_three g hg0, mul_one])
  change upperRightHom ((a : ℝ) / 3) * mapGL ℝ g =
    mapGL ℝ g' * upperRightHom ((a : ℝ) / 3) at hmul
  refine ⟨g', ?_, by rw [hmul, mul_inv_cancel_right]⟩
  have hg'0 : g' ∈ Gamma0 63 := by
    rw [Gamma0_mem, hC]
    exact Gamma0_mem.mp hg0
  let v : (ZMod 63)ˣ := gamma0UnitMap 63 ⟨g', hg'0⟩
  refine mem_gammaDelta_iff.mpr ⟨hg'0, v, ?_, rfl⟩
  have huv : ZMod.unitsMap (by decide : 21 ∣ 63) v = ZMod.unitsMap (by decide : 21 ∣ 63) u := by
    apply Units.ext
    have hu21 : (↑(ZMod.unitsMap (by decide : 21 ∣ 63) u) : ZMod 21) = (g 1 1 : ZMod 21) := by
      simpa [ZMod.unitsMap] using congrArg (ZMod.castHom (by decide : 21 ∣ 63) (ZMod 21)) he
    rw [hu21]
    have hv21 : (↑(ZMod.unitsMap (by decide : 21 ∣ 63) v) : ZMod 21) = (g' 1 1 : ZMod 21) := by
      simp [v, ZMod.unitsMap]
    rw [hv21, hD]
    push_cast
    ring_nf
    simp [show (21 : ZMod 21) = 0 by decide]
  change exceptionalCharacter63.toUnitHom v = 1
  change exceptionalCharacter63.toUnitHom u = 1 at hu
  simp only [exceptionalCharacter63, DirichletCharacter.changeLevel_toUnitHom,
    MonoidHom.comp_apply] at hu ⊢
  rwa [huv]

/-- The translation by any integral multiple of one third normalizes the level. -/
theorem conj_third_etaLevel63 (a : ℤ) :
    ConjAct.toConjAct (upperRightHom ((a : ℝ) / 3))⁻¹ • etaLevel63 = etaLevel63 := by
  refine le_antisymm (Subgroup.pointwise_smul_subset_iff.mpr ?_) (etaLevel63_le_conj_third a)
  have he : upperRightHom (((-a : ℤ) : ℝ) / 3) = (upperRightHom ((a : ℝ) / 3))⁻¹ := by
    rw [Int.cast_neg, neg_div, AddChar.map_neg_eq_inv]
  simpa only [he, map_inv, inv_inv] using etaLevel63_le_conj_third (-a)

/-- Translation of a cusp form by an integer multiple of one third. -/
def translateThird (a : ℤ) (f : CuspForm etaLevel63 2) : CuspForm etaLevel63 2 :=
  CuspForm.restrict (etaLevel63_le_conj_third a) (CuspForm.translate f (upperRightHom ((a : ℝ) / 3)))

@[simp]
theorem translateThird_apply (a : ℤ) (f : CuspForm etaLevel63 2) (τ : ℍ) :
    translateThird a f τ = f (((a : ℝ) / 3) +ᵥ τ) := by
  simp only [translateThird, CuspForm.coe_restrict, CuspForm.coe_translate,
    TauCeti.ModularForm.slash_upperRightHom_apply]

/-- The linear endomorphism induced by translation by an integer multiple of one third. -/
def translateThirdLinear (a : ℤ) : Module.End ℂ (CuspForm etaLevel63 2) where
  toFun := translateThird a
  map_add' f g := by
    ext τ
    simp [translateThird_apply]
  map_smul' c f := by
    ext τ
    simp [translateThird_apply]

theorem one_mem_strictPeriods_etaLevel63 : (1 : ℝ) ∈ etaLevel63.strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  apply Subgroup.map_mono (gamma1_le_gammaDelta 63 delta63)
  exact Subgroup.mem_strictPeriods_iff.mp (one_mem_strictPeriods_Gamma1_map 63)

/-- Translation by `a/3` multiplies the coefficient of `qⁿ` by `exp(2πian/3)`. -/
theorem translateThird_qExpansion_coeff (a : ℤ) (f : CuspForm etaLevel63 2) (n : ℕ) :
    (qExpansion 1 (translateThird a f)).coeff n =
      Complex.exp (2 * Real.pi * Complex.I * a * n / 3) * (qExpansion 1 f).coeff n := by
  have hp := one_mem_strictPeriods_etaLevel63
  have hv := TauCeti.UpperHalfPlane.qExpansion_vadd (h := (1 : ℝ)) (f := (f : ℍ → ℂ))
    one_pos (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos hp) ((a : ℝ) / 3)
  have hf : (⇑(translateThird a f) : ℍ → ℂ) = fun τ => f (((a : ℝ) / 3) +ᵥ τ) := by
    funext τ
    exact translateThird_apply a f τ
  rw [hf, hv, PowerSeries.coeff_rescale, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- A finite Fourier projector for the coefficient multiplier `Φ` on residues modulo three. -/
def filterThird (Φ : ZMod 3 → ℂ) (f : CuspForm etaLevel63 2) : CuspForm etaLevel63 2 :=
  (3 : ℂ)⁻¹ • ∑ a : ZMod 3, 𝓕 Φ a • translateThird (a.val : ℤ) f

theorem filterThird_apply (Φ : ZMod 3 → ℂ) (f : CuspForm etaLevel63 2) (τ : ℍ) :
    filterThird Φ f τ = (3 : ℂ)⁻¹ * ∑ a : ZMod 3, 𝓕 Φ a * f (((a.val : ℝ) / 3) +ᵥ τ) := by
  simp only [filterThird, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, translateThird_apply, Int.cast_natCast]

theorem filterThird_qExpansion_coeff (Φ : ZMod 3 → ℂ)
    (f : CuspForm etaLevel63 2) (n : ℕ) :
    (qExpansion 1 (filterThird Φ f)).coeff n = Φ n * (qExpansion 1 f).coeff n := by
  have hp := one_mem_strictPeriods_etaLevel63
  have hinv (m : ZMod 3) : Φ m = (3 : ℂ)⁻¹ * ∑ a, 𝓕 Φ a * stdAddChar (a * m) := by
    conv_lhs => rw [← LinearEquiv.symm_apply_apply dft Φ]
    norm_num [ZMod.invDFT_apply, mul_comm]
  have hq (a : ZMod 3) (m : ℕ) (τ : ℍ) :
      Function.Periodic.qParam 1 ((((a.val : ℝ) / 3) +ᵥ τ : ℍ) : ℂ) ^ m =
        stdAddChar (a * (m : ZMod 3)) * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    have ham : a * (m : ZMod 3) = ((a.val * m : ℕ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [ham, ZMod.stdAddChar_coe, coe_vadd, Function.Periodic.qParam,
      Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (Φ m * (qExpansion 1 f).coeff m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (filterThird Φ f τ) := by
    intro τ
    rw [filterThird_apply]
    refine ((hasSum_sum fun a _ ↦ (_root_.ModularForm.hasSum_qExpansion
      (f : _root_.ModularForm etaLevel63 2) one_pos hp (((a.val : ℝ) / 3) +ᵥ τ)).mul_left
      (𝓕 Φ a)).mul_left (3 : ℂ)⁻¹).congr_fun fun m ↦ ?_
    simp only [hinv, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hq]
    have hcoe : (⇑(ModularFormClass.modularForm f) : ℍ → ℂ) = ⇑f := rfl
    rw [hcoe]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos hp key n).symm

/-- Retain just the coefficients in the residue class `j` modulo 3. -/
def residueCuspForm (j : ZMod 3) (f : CuspForm etaLevel63 2) : CuspForm etaLevel63 2 :=
  filterThird (fun n => if n = j then 1 else 0) f

@[simp]
theorem residueCuspForm_qExpansion_coeff (j : ZMod 3) (f : CuspForm etaLevel63 2) (n : ℕ) :
    (qExpansion 1 (residueCuspForm j f)).coeff n =
      if (n : ZMod 3) = j then (qExpansion 1 f).coeff n else 0 := by
  rw [residueCuspForm, filterThird_qExpansion_coeff]
  split <;> simp

end
end Paper60.Level63
