import L75Checks
import Paper60.NearHurwitzWork.L75Genus
import Paper60.IndependentWork.HeckeInclusion.Result

/-! Fifteen weight-two cusp forms on the intermediate curve at level 75. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper60.Lemma82.Chart75

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  ModularForm Paper60.IndependentWork.HeckeInclusion Paper60.NearHurwitzWork.L75
open scoped MatrixGroups ModularForm
local notation "emb" => GaussianInt.toComplex

def product (r : Fin 15) (j k : Fin 4) : ModularForm G1 2 :=
  (E (lhsId r) j).mul (E (rhsId r) k)

def combination (r : Fin 15) : ModularForm G1 2 :=
  ∑ j, ∑ k, emb (weights r j k) • product r j k

private theorem expand (r : Fin 15) (d : ℕ) (X Y : Fin 3 → ℂ) :
    let a := lhsId r
    let b := rhsId r
    (∑ j, ∑ k, emb (weights r j k) *
      ((emb (U a d j) * X a + emb (V a d j) * Y a) *
       (emb (U b d k) * X b + emb (V b d k) * Y b))) =
      emb (total r (U a d) (U b d)) * (X a * X b) +
      emb (total r (V a d) (V b d)) * (Y a * Y b) +
      emb (total r (U a d) (V b d)) * (X a * Y b) +
      emb (total r (V a d) (U b d)) * (Y a * X b) := by
  dsimp only
  simp only [total, map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem zeroAt (r : Fin 15) (γ : SL(2, ℤ)) : constantTermAt γ (combination r) = 0 := by
  choose X Y h using fun a => boundary a γ
  let d := Int.gcd (γ 1 0) 75
  have hd : d ∈ Nat.divisors 75 :=
    Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), by decide⟩
  have he (j k : Fin 4) : constantTermAt γ (product r j k) =
      (emb (U (lhsId r) d j) * X (lhsId r) + emb (V (lhsId r) d j) * Y (lhsId r)) *
      (emb (U (rhsId r) d k) * X (rhsId r) + emb (V (rhsId r) d k) * Y (rhsId r)) := by
    change constantTermAt γ ((E _ _).mul (E _ _)) = _
    rw [constantTermAt_mul, h, h]
    rfl
  simp only [combination, map_sum, map_smul, smul_eq_mul, he]
  rw [expand]
  obtain ⟨h1,h2,h3⟩ := boundaries r d hd
  rw [h1,h2,map_zero,zero_mul,zero_mul,zero_add,zero_add]
  rcases h3 with ⟨h3,h4⟩ | ⟨e,h3⟩
  · rw [h3,h4,map_zero,zero_mul,zero_mul,add_zero]
  · rw [eq_neg_of_add_eq_zero_left h3, map_neg, e]
    ring

theorem cuspidal (r : Fin 15) : combination r ∈ cuspFormSubmodule G1 2 := by
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  exact zeroAt r

def fc (r : Fin 15) : S1 75 := (cuspidal r).choose
theorem coe_fc (r : Fin 15) : (fc r : ℍ → ℂ) = (combination r : ℍ → ℂ) :=
  congrArg (fun f : ModularForm G1 2 => (f : ℍ → ℂ)) (cuspidal r).choose_spec

def value (r : Fin 15) (x : ZMod 75) := valZ (lhsId r) x * valZ (rhsId r) x

theorem diamond_product (r : Fin 15) (j k : Fin 4) (u : (ZMod 75)ˣ) :
    diamondOp 2 u (product r j k) = emb (value r u) • product r j k := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  have ee (a : Fin 3) (i : Fin 4) :
      (E a i : ℍ → ℂ) ∣[(1 : ℤ)] (b : SL(2, ℤ)) =
        emb (valZ a u) • (E a i : ℍ → ℂ) := by
    have hc := congrArg (fun f : ModularForm G1 1 => (f : ℍ → ℂ)) (dia_E a i u)
    rw [coe_diamondOp 1 u b hb, FunLike.coe_smul] at hc
    exact hc
  apply DFunLike.coe_injective
  rw [coe_diamondOp 2 u b hb, FunLike.coe_smul]
  change ((E (lhsId r) j : ℍ → ℂ) * (E (rhsId r) k : ℍ → ℂ)) ∣[(1 + 1 : ℤ)] (b : SL(2, ℤ)) = _
  rw [ModularForm.mul_slash_SL2, ee, ee, smul_mul_smul_comm, value, map_mul]
  rfl

theorem diamond_fc (r : Fin 15) (u : (ZMod 75)ˣ) :
    diamondOpCusp 2 u (fc r) = emb (value r u) • fc r := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  have hc : diamondOp 2 u (combination r) = emb (value r u) • combination r := by
    simp only [combination, map_sum, map_smul, diamond_product, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have h := congrArg (fun f : ModularForm G1 2 => (f : ℍ → ℂ)) hc
  rw [coe_diamondOp 2 u b hb, FunLike.coe_smul] at h
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_fc]
  exact h

abbrev SX := SH (gammaDelta 75 D75)
abbrev h1 := gamma1_le_gammaDelta 75 D75
abbrev h0 := gammaDelta_le_gamma0 75 D75

theorem range_fc (r : Fin 15) : fc r ∈ LinearMap.range (resH h1) := by
  rw [mem_range_resH_iff h1 h0]
  intro b hb
  obtain ⟨x, hx, hxb⟩ := Subgroup.mem_map.mp hb
  have hxb' : x = b := Subtype.ext hxb
  subst hxb'
  have hmem : ((Gamma0Map 75).toHomUnits x : ZMod 75) ∈ S75 := mem_D75_iff.mp hx
  have hv : ∀ i, ∀ z ∈ S75, value i z = 1 := by decide +kernel
  rw [diamond_fc, hv r _ hmem, map_one, one_smul]

def form (r : Fin 15) : SX := (range_fc r).choose

theorem res_form (r : Fin 15) : resH h1 (form r) = fc r := (range_fc r).choose_spec

theorem diamond_form (r : Fin 15) (u : (ZMod 75)ˣ) :
    diamondH h1 h0 u (form r) = emb (value r u) • form r := by
  apply resH_injective h1
  rw [resH_diamondH, res_form, diamond_fc, map_smul, res_form]

theorem coeff_form (r : Fin 15) (n : ℕ) :
    (qExpansion 1 (form r : ℍ → ℂ)).coeff n = emb (coef r n) := by
  let l := (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 75) (2 : ℤ))
  have hl (j k) : l (product r j k) = emb (conv (lhsId r) (rhsId r) j k n) := by
    change (qExpansion 1 (⇑(E (lhsId r) j) * ⇑(E (rhsId r) k))).coeff n = _
    rw [ModularForm.qExpansion_mul_coe one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 75)
      (E _ _) (E _ _), PowerSeries.coeff_mul, conv, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_E, coeff_E, map_mul]
  have hcoe : (form r : ℍ → ℂ) = (combination r : ℍ → ℂ) := by
    rw [← coe_fc, ← res_form, coe_resH]
  rw [hcoe]
  change l (combination r) = _
  simp only [combination, coef, map_sum, map_smul, smul_eq_mul, hl, map_mul]

end Paper60.Lemma82.Chart75
