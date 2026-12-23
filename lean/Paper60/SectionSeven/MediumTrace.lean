import Paper60.CharacterHeckeWork.ResidualTraceAssembly.Result
import Paper60.CharacterHeckeWork.CM540.Source15
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-! Strict good-prime trace bounds for the index-two residual levels of Section 7. -/

namespace Paper60.SectionSeven.MediumTrace

open CongruenceSubgroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped ModularForm UpperHalfPlane

private theorem T7_E27 :
    heckeGamma0 27 7 Hecke972.E27 = ((-1 : ℝ) : ℂ) • Hecke972.E27 := by
  apply Hecke972.eq_of_coeff27
  intro n hn
  rw [← Hecke510.coeffLin_apply 27 n (((-1 : ℝ) : ℂ) • Hecke972.E27), map_smul, Hecke510.coeffLin_apply, smul_eq_mul,
    Hecke510.coeff_hecke (by norm_num) (by norm_num),
    Hecke972.coeff_E27 (n := 7 * n) (by omega), Hecke972.coeff_E27 (n := n) (by omega),
    Hecke972.coeff_E27 (n := n / 7) (by omega)]
  have check : ∀ i : Fin 7, Hecke972.jet27.getD (7 * i) 0 +
      (if 7 ∣ (i : ℕ) then 7 * Hecke972.jet27.getD (i / 7) 0 else 0) =
      -1 * Hecke972.jet27.getD i 0 := by decide +kernel
  have hc := check ⟨n, by omega⟩
  simp only at hc
  split_ifs with h
  · simp only [h, ite_true] at hc
    exact_mod_cast hc
  · simp only [h, ite_false] at hc
    exact_mod_cast hc

theorem strictTrace_216 : ∃ p, p.Prime ∧ ¬ p ∣ 216 ∧ StrictTraceDelta 216 p := by
  refine ⟨7, by norm_num, by decide, strictTraceDelta_of_X0 (by norm_num)
    (strictTraceX0_of (c := 64) (by norm_num) ?_)⟩
  have h := (Hecke1440.trace_sq_ge_of_two_eigen (N := 216)
    (show 36 ∣ 216 by decide) (show 27 ∣ 216 by decide)
    (p := 7) (by norm_num) (by decide)
    Hecke720.E36_ne_zero Hecke972.E27_ne_zero Hecke720.T36_E36_real T7_E27 (by norm_num)).1
  rw [show (216 / 36 : ℕ).divisors.card = 4 by decide,
    show (216 / 27 : ℕ).divisors.card = 4 by decide] at h
  norm_num at h
  linarith


private theorem strictTraceDelta_seven_of_sources30_20 (N : ℕ) [NeZero N]
    (h : 30 ∣ N ∧ 20 ∣ N ∧ ¬ 7 ∣ N ∧
      16 < 4 * (N / 30).divisors.card + (N / 20).divisors.card) :
    ∃ p, p.Prime ∧ ¬ p ∣ N ∧ StrictTraceDelta N p := by
  refine ⟨7, by norm_num, h.2.2.1, strictTraceDelta_of_X0 (by norm_num) ?_⟩
  exact strictTraceX0_of (by norm_num)
    (Paper60.CharacterHeckeWork.Hecke600.gamma0_T7_sq_gt_of_30_20 N h)

theorem strictTrace_240 : ∃ p, p.Prime ∧ ¬ p ∣ 240 ∧ StrictTraceDelta 240 p :=
  strictTraceDelta_seven_of_sources30_20 240 (by decide)

theorem strictTrace_300 : ∃ p, p.Prime ∧ ¬ p ∣ 300 ∧ StrictTraceDelta 300 p :=
  strictTraceDelta_seven_of_sources30_20 300 (by decide)


/-- The nontrivial quadratic twist of the level-15 eta form gives a level-45
eigenform with the opposite eigenvalue at 11. -/
private theorem exists_T11_E45 :
    ∃ f : SH (Gamma0 45), f ≠ 0 ∧ heckeGamma0 45 11 f = (4 : ℂ) • f := by
  let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let χ : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ^ 2 = 1 := by
    have h := ((quadraticChar_isQuadratic (ZMod 3)).comp (Int.castRingHom ℂ)).inv
    rw [pow_two]
    change χ * χ = 1
    calc
      χ * χ = χ * χ⁻¹ := congrArg (χ * ·) h.symm
      _ = 1 := mul_inv_cancel χ
  have hχ11 : χ (↑(11 : ℕ) : ZMod 3) = -1 := by
    change χ (11 : ZMod 3) = -1
    have h : (11 : ZMod 3) = -1 := by decide
    rw [h]
    simp only [χ, MulChar.ringHomComp_apply]
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide),
      ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  let E := resH (Gamma1_le_Gamma0 15) CM540.E15
  have hE : E ∈ cuspFormCharSpace 2 1 := by
    apply (mem_cuspFormCharSpace_one_iff_diamondOpCusp E).mpr
    intro d
    exact Hecke510.diamond_gamma0 d CM540.E15
  let hNL : 15 * 3 ∣ 45 := by decide
  let hML : 3 * 3 ∣ 45 := by decide
  let F : S1 45 := CuspForm.twist χ hNL hML E
  have hF : F ∈ cuspFormCharSpace 2 1 := by
    have hsquare : (χ.toUnitHom.comp (ZMod.unitsMap (dvd_of_mul_left_dvd hML))) ^ 2 = 1 := by
      ext u
      let v := ZMod.unitsMap (dvd_of_mul_left_dvd hML) u
      have h := DFunLike.congr_fun hχ (v : ZMod 3)
      rw [MulChar.pow_apply_coe, MulChar.one_apply v.isUnit] at h
      simpa only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom, v] using h
    have h := CuspForm.twist_mem_cuspFormCharSpace χ hNL hML hE
    have hone : (1 : (ZMod 45)ˣ →* ℂˣ) * 1 = 1 := by
      ext u
      simp
    rw [MonoidHom.one_comp, hsquare, hone] at h
    exact h
  obtain ⟨f, hf⟩ := (mem_range_resH_iff (Gamma1_le_Gamma0 45) le_rfl F).mpr
    (fun b _ ↦ (mem_cuspFormCharSpace_one_iff_diamondOpCusp F).mp hF _)
  have hcoeff : (qExpansion 1 (F : ℍ → ℂ)).coeff 1 = 1 := by
    dsimp only [F]
    rw [CuspForm.qExpansion_twist_coeff, Nat.cast_one, map_one, one_mul]
    exact CM540.coeff_one_E15
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    rw [hf0, map_zero] at hf
    rw [← hf, FunLike.coe_zero, qExpansion_zero, map_zero] at hcoeff
    exact zero_ne_one hcoeff
  · have hTE : heckeTCuspNat 2 11 E = (-4 : ℂ) • E := by
      change heckeTCuspNat 2 11 (resH (Gamma1_le_Gamma0 15) CM540.E15) = _
      rw [← resH_heckeH (Gamma1_le_Gamma0 15) le_rfl 11 CM540.E15]
      change resH (Gamma1_le_Gamma0 15) (heckeGamma0 15 11 CM540.E15) = _
      rw [CM540.T11_E15, map_smul]
    have hTF := CuspForm.heckeTCuspNat_twist_eq_smul χ hNL hML hE
      (p := 11) (by norm_num) (by decide) hTE
    rw [hχ11] at hTF
    norm_num at hTF
    apply resH_injective (Gamma1_le_Gamma0 45)
    rw [resH_heckeH, map_smul, hf]
    exact hTF

/-- At levels divisible by 45, the level-15 eta form and its quadratic twist
contribute to distinct eigenspaces of the good Hecke operator at 11. -/
theorem gamma0_T11_sq_ge_of_15_45 (N : ℕ) [NeZero N] (h45 : 45 ∣ N) (h11 : ¬ 11 ∣ N) :
    16 * ((N / 15).divisors.card : ℝ) + 16 * ((N / 45).divisors.card : ℝ) ≤
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 11 ^ 2)).re := by
  obtain ⟨f, hf, hT⟩ := exists_T11_E45
  have hT15 : heckeGamma0 15 11 CM540.E15 = ((-4 : ℝ) : ℂ) • CM540.E15 := by
    simpa using CM540.T11_E15
  have hT45 : heckeGamma0 45 11 f = ((4 : ℝ) : ℂ) • f := by
    simpa using hT
  have hp : Nat.Prime 11 := by norm_num
  have h := (Hecke1440.trace_sq_ge_of_two_eigen (dvd_trans (by decide : 15 ∣ 45) h45) h45
    (p := 11) hp ((hp.coprime_iff_not_dvd).mpr h11)
    CM540.E15_ne_zero hf hT15 hT45 (by norm_num)).1
  norm_num at h
  exact h

theorem strictTrace_270 : ∃ p, p.Prime ∧ ¬ p ∣ 270 ∧ StrictTraceDelta 270 p := by
  have h := gamma0_T11_sq_ge_of_15_45 270 (by decide) (by decide)
  rw [show (270 / 15 : ℕ).divisors.card = 6 by decide,
    show (270 / 45 : ℕ).divisors.card = 4 by decide] at h
  norm_num at h
  refine ⟨11, by norm_num, by decide, strictTraceDelta_of_X0 (by norm_num)
    (strictTraceX0_of (c := 144) (by norm_num) ?_)⟩
  linarith

end Paper60.SectionSeven.MediumTrace
