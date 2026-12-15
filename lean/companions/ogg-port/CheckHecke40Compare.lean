import CheckFLTNewformHeckeCharacters
import CheckLevelGroup
import Theorems.Thm_CuspForm_qCoeff_heckeTLinH_eq_qCoeff_mul_add_pow_mul_qCoeff_diamondLinH
import Paper60.Row40Hecke.Result

/-! # Geometric comparisons at level 40

The operator at 7 is compared coefficient by coefficient, including the term
from ⟨7⟩ at indices divisible by 7. The diamond comparison uses a common
representative in Γ₀(40). We record the resulting integral relations in
the kernel of FLT's evaluation on the row 16 cusp space. -/

set_option autoImplicit false

namespace Paper60.Row40Hecke.Compare

open IndependentWork.HeckeInclusion OggHecke
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

open MvPolynomial

private def i7 : GoodHeckeGen 40 ∅ := .inl ⟨7, by decide, by decide, by simp⟩

/-- The good Hecke generator at 7. -/
def h : MvPolynomial (GoodHeckeGen 40 ∅) ℤ := X i7

/-- The diamond generator at 7. -/
def e : MvPolynomial (GoodHeckeGen 40 ∅) ℤ := X (.inr d7)

/-- The diamond generator at 9. -/
def d : MvPolynomial (GoodHeckeGen 40 ∅) ℤ := X (.inr d9)

/-- The two cusp spaces agree by the identity on functions. -/
def identify : CuspForm (CohCarrier.GammaH 40 Da) 2 ≃ₗ[ℂ] SX where
  toFun := CuspForm.restrict (Subgroup.map_mono (OggPort.gammaH_eq_gammaDelta 40 Da).ge)
  invFun := CuspForm.restrict (Subgroup.map_mono (OggPort.gammaH_eq_gammaDelta 40 Da).le)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two diamond actions use the same slash operator on functions. -/
theorem compare_diamond (u : (ZMod 40)ˣ) :
    identify.conjRingEquiv (cuspHeckeGenerator 40 Da ∅ (.inr u)) =
      diamondH gamma1_le_row16 row16_le_gamma0 u := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  have hb' : CohCarrier.gamma0Units 40 b = u :=
    (show CohCarrier.gamma0Units 40 b = (Gamma0Map 40).toHomUnits b from Units.ext rfl).trans hb
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row16
  rw [resH_diamondH]
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb]
  exact CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD 40 Da 2) u b hb' (identify.symm f)

theorem compare_e : identify.conjRingEquiv (cuspHeckeEval 40 Da ∅ e) = E7X := by
  rw [e, cuspHeckeEval_X, compare_diamond]
  rfl

theorem compare_d : identify.conjRingEquiv (cuspHeckeEval 40 Da ∅ d) = delta := by
  rw [d, cuspHeckeEval_X, compare_diamond]
  rfl

private theorem coeff_T7X (f : SX) (m : ℕ) :
    ModularFormClass.qCoeff (T7X f) m = ModularFormClass.qCoeff f (7 * m) +
      if 7 ∣ m then 7 * ModularFormClass.qCoeff (E7X f) (m / 7) else 0 := by
  change (qExpansion 1 (resH gamma1_le_row16
    (heckeH gamma1_le_row16 row16_le_gamma0 7 f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (resH gamma1_le_row16 f : ℍ → ℂ)).coeff (7 * m) +
      if 7 ∣ m then 7 * (qExpansion 1 (resH gamma1_le_row16
        (diamondH gamma1_le_row16 row16_le_gamma0 d7 f) : ℍ → ℂ)).coeff (m / 7)
      else 0
  rw [resH_heckeH, resH_diamondH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2
    (by decide : Nat.Prime 7) (resH gamma1_le_row16 f) m
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 7 40)] at he
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- FLT's Hecke operator on the row 16 curve is the operator used upstairs. -/
theorem compare_h : identify.conjRingEquiv (cuspHeckeEval 40 Da ∅ h) = T7X := by
  rw [h, cuspHeckeEval_X]
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row16
  apply CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map 40)
  apply PowerSeries.ext
  intro m
  have hc := CuspForm.qCoeff_heckeTLinH_eq_qCoeff_mul_add_pow_mul_qCoeff_diamondLinH
    40 Da 2 (by decide : Nat.Prime 7) (by decide) (identify.symm f) m
  change ModularFormClass.qCoeff (identify.conjRingEquiv (cuspHeckeGenerator 40 Da ∅ i7) f) m =
    ModularFormClass.qCoeff f (m * 7) + (↑(7 : ℕ) : ℂ) ^ ((2 : ℤ) - 1) *
      (if 7 ∣ m then ModularFormClass.qCoeff
        (identify.conjRingEquiv (cuspHeckeGenerator 40 Da ∅ (.inr d7)) f) (m / 7) else 0) at hc
  change ModularFormClass.qCoeff (identify.conjRingEquiv (cuspHeckeGenerator 40 Da ∅ i7) f) m =
    ModularFormClass.qCoeff (T7X f) m
  rw [compare_diamond, Nat.mul_comm m 7] at hc
  rw [hc, coeff_T7X]
  split <;> norm_num [E7X]

theorem E_sq : E7X ^ 2 = delta := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row16
  rw [pow_two]
  change resH gamma1_le_row16 (E7X (E7X f)) = _
  rw [E7X, delta, resH_diamondH, resH_diamondH, resH_diamondH,
    ← LinearMap.comp_apply, ← diamondOpCusp_mul, show d7 * d7 = d9 from Units.ext (by decide)]

theorem E_fourth : E7X ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, E_sq, pow_two, delta_sq]

theorem E_cube : E7X ^ 3 = diamondH gamma1_le_row16 row16_le_gamma0 d7⁻¹ := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row16
  rw [pow_succ, E_sq]
  change resH gamma1_le_row16 (delta (E7X f)) = _
  rw [E7X, delta, resH_diamondH, resH_diamondH, resH_diamondH,
    ← LinearMap.comp_apply, ← diamondOpCusp_mul, show d9 * d7 = d7⁻¹ from
      eq_inv_iff_mul_eq_one.mpr (Units.ext (by decide))]

theorem B_eq_E_cube_mul_T_sq : E7X ^ 3 * T7X ^ 2 = BX := by
  rw [E_cube, pow_two, BX_eq, mul_assoc]

theorem cusp_square : cuspHeckeEval 40 Da ∅ (e ^ 2 - d) = 0 := by
  apply identify.conjRingEquiv.injective
  simp only [map_sub, map_pow, map_zero, compare_e, compare_d, E_sq, sub_self]

theorem cusp_fourth : cuspHeckeEval 40 Da ∅ (e ^ 4 - 1) = 0 := by
  apply identify.conjRingEquiv.injective
  simp only [map_sub, map_pow, map_one, map_zero, compare_e, E_fourth, sub_self]

/-- The factor 1 + ⟨7⟩² puts the input in the invariant subspace of the cover. -/
theorem cusp_plus : cuspHeckeEval 40 Da ∅
    ((e ^ 3 * h ^ 2 - 4) * (e ^ 3 * h ^ 2 - 16) * (1 + e ^ 2)) = 0 := by
  apply identify.conjRingEquiv.injective
  simp only [map_sub, map_pow, map_one, map_zero, map_mul, map_add, map_ofNat,
    compare_e, compare_h, E_sq, B_eq_E_cube_mul_T_sq]
  apply LinearMap.ext
  intro f
  change ((BX - 4) * (BX - 16)) (f + delta f) = 0
  apply B_quadratic_of_delta
  rw [map_add, delta_delta, add_comm]

/-- The anti-invariant vanishing is the only extra input here. -/
theorem cusp_minus (hminus : ∀ f : SX, delta f = -f → T7X f = 0) :
    cuspHeckeEval 40 Da ∅ (h * (1 - e ^ 2)) = 0 := by
  apply identify.conjRingEquiv.injective
  simp only [map_sub, map_pow, map_one, map_zero, map_mul, compare_e, compare_h, E_sq]
  apply LinearMap.ext
  intro f
  change T7X (f - delta f) = 0
  apply hminus
  rw [map_sub, delta_delta, neg_sub]

#print axioms compare_diamond
#print axioms compare_e
#print axioms compare_d
#print axioms compare_h
#print axioms cusp_square
#print axioms cusp_fourth
#print axioms cusp_plus
#print axioms cusp_minus

end

end Paper60.Row40Hecke.Compare
