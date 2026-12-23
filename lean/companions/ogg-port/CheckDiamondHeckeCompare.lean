import CheckFLTNewformHeckeCharacters
import CheckLevelGroup
import Theorems.Thm_CuspForm_qCoeff_heckeTLinH_eq_qCoeff_mul_add_pow_mul_qCoeff_diamondLinH
import Paper60.IndependentWork.HeckeInclusion.Result

/-! Compare both operators on the weight-two cusp space of any intermediate
curve. The comparison at a good prime keeps the diamond term at all indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.DiamondCompare

open IndependentWork.HeckeInclusion OggHecke
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane
noncomputable section

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "S" => SH (gammaDelta N Δ)
local notation "h₁" => gamma1_le_gammaDelta N Δ
local notation "h₀" => gammaDelta_le_gamma0 N Δ

def identify : CuspForm (CohCarrier.GammaH N Δ) 2 ≃ₗ[ℂ] S where
  toFun := CuspForm.restrict (Subgroup.map_mono (gammaH_eq_gammaDelta N Δ).ge)
  invFun := CuspForm.restrict (Subgroup.map_mono (gammaH_eq_gammaDelta N Δ).le)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def eval : MvPolynomial (GoodHeckeGen N ∅) ℤ →+* Module.End ℂ S :=
  (identify N Δ).conjRingEquiv.toRingHom.comp (cuspHeckeEval N Δ ∅)

theorem eval_kernel (x : MvPolynomial (GoodHeckeGen N ∅) ℤ) (hx : eval N Δ x = 0) :
    cuspHeckeEval N Δ ∅ x = 0 :=
  (identify N Δ).conjRingEquiv.injective (hx.trans (map_zero _).symm)

theorem compare_diamond (u : (ZMod N)ˣ) :
    (identify N Δ).conjRingEquiv (cuspHeckeGenerator N Δ ∅ (.inr u)) =
      diamondH h₁ h₀ u := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  have hb' : CohCarrier.gamma0Units N b = u :=
    (show CohCarrier.gamma0Units N b = (Gamma0Map N).toHomUnits b from Units.ext rfl).trans hb
  apply LinearMap.ext
  intro f
  apply resH_injective h₁
  rw [resH_diamondH]
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb]
  exact CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD N Δ 2) u b hb'
    ((identify N Δ).symm f)

theorem eval_diamond (u : (ZMod N)ˣ) :
    eval N Δ (MvPolynomial.X (.inr u)) = diamondH h₁ h₀ u := by
  change (identify N Δ).conjRingEquiv (cuspHeckeEval N Δ ∅ _) = _
  rw [cuspHeckeEval_X, compare_diamond]

theorem diamond_trivial (u : (ZMod N)ˣ) (hu : u ∈ Δ) :
    diamondH h₁ h₀ u = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective h₁
  rw [resH_diamondH]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta N Δ :=
    Subgroup.mem_map_of_mem _ (show (Gamma0Map N).toHomUnits b ∈ Δ from hb.symm ▸ hu)
  have h := (mem_range_resH_iff h₁ h₀ _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

theorem diamond_square (u : (ZMod N)ˣ) (hu : u * u ∈ Δ) :
    diamondH h₁ h₀ u ^ 2 = 1 := by
  rw [← diamond_trivial N Δ _ hu]
  apply LinearMap.ext
  intro f
  apply resH_injective h₁
  rw [pow_two, mul_apply_eq_comp, resH_diamondH, resH_diamondH, resH_diamondH,
    ← LinearMap.comp_apply, ← diamondOpCusp_mul]

variable {p : ℕ} [NeZero p] (hp : Nat.Prime p) (hgood : ¬ p ∣ N)
local notation "uₚ" => ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)

private theorem coeff (f : S) (m : ℕ) :
    ModularFormClass.qCoeff (heckeH h₁ h₀ p f) m = ModularFormClass.qCoeff f (p * m) +
      if p ∣ m then (p : ℂ) * ModularFormClass.qCoeff (diamondH h₁ h₀ uₚ f) (m / p)
      else 0 := by
  change (qExpansion 1 (resH h₁ (heckeH h₁ h₀ p f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (resH h₁ f : ℍ → ℂ)).coeff (p * m) +
      if p ∣ m then (p : ℂ) * (qExpansion 1 (resH h₁
        (diamondH h₁ h₀ uₚ f) : ℍ → ℂ)).coeff (m / p) else 0
  rw [resH_heckeH, resH_diamondH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2
    hp (resH h₁ f) m
  rw [diamondOpCuspNat_of_coprime 2 (hp.coprime_iff_not_dvd.mpr hgood)] at he
  norm_num [heckeTCuspNat] at he ⊢
  exact he

theorem eval_hecke : eval N Δ (MvPolynomial.X (Sum.inl ⟨p, hp, hgood, by simp⟩ : GoodHeckeGen N ∅)) = heckeH h₁ h₀ p := by
  change (identify N Δ).conjRingEquiv (cuspHeckeEval N Δ ∅ _) = _
  rw [cuspHeckeEval_X]
  apply LinearMap.ext
  intro f
  apply resH_injective h₁
  apply CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N)
  apply PowerSeries.ext
  intro m
  have hc := CuspForm.qCoeff_heckeTLinH_eq_qCoeff_mul_add_pow_mul_qCoeff_diamondLinH
    N Δ 2 hp hgood ((identify N Δ).symm f) m
  change ModularFormClass.qCoeff ((identify N Δ).conjRingEquiv (cuspHeckeGenerator N Δ ∅ (Sum.inl ⟨p, hp, hgood, by simp⟩ : GoodHeckeGen N ∅)) f) m =
    ModularFormClass.qCoeff f (m * p) + (p : ℂ) ^ ((2 : ℤ) - 1) *
      (if p ∣ m then ModularFormClass.qCoeff
        ((identify N Δ).conjRingEquiv (cuspHeckeGenerator N Δ ∅ (.inr uₚ)) f) (m / p) else 0) at hc
  change ModularFormClass.qCoeff ((identify N Δ).conjRingEquiv (cuspHeckeGenerator N Δ ∅ (Sum.inl ⟨p, hp, hgood, by simp⟩ : GoodHeckeGen N ∅)) f) m =
    ModularFormClass.qCoeff (heckeH h₁ h₀ p f) m
  rw [compare_diamond, Nat.mul_comm m p] at hc
  rw [hc, coeff N Δ hp hgood]
  split <;> norm_num

#print axioms eval_kernel
#print axioms eval_diamond
#print axioms eval_hecke
#print axioms diamond_trivial
#print axioms diamond_square

end
end Paper60.OggPort.DiamondCompare
