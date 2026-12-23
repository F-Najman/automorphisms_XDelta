import L75Forms
import L75SampleChecks
import L82Level75
import P41Genus
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! A simultaneous basis for the diamonds and T₁₁. Two missing directions
in the quadratic character space are obtained by applying T₂. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Paper60.Lemma82.Chart75
open UpperHalfPlane TauCeti HeckeRing.GL2 ModularForm CongruenceSubgroup Module
open Paper60.IndependentWork.HeckeInclusion PowerSeries Paper60.NearHurwitzWork.L75
open scoped MatrixGroups
local notation "emb" => GaussianInt.toComplex

def d2 : (ZMod 75)ˣ := ZMod.unitOfCoprime 2 (by decide)
abbrev D2 := diamondH h1 h0 d2
abbrev D11 := diamondH h1 h0 d11_75
abbrev T2 := heckeH h1 h0 2
abbrev T11 := heckeH h1 h0 11

def piece (i : Fin 17) : SX :=
  emb (alpha i) • form (seed i) + emb (beta i) • T2 (form (seed i))

theorem val2 : ∀ i, value (seed i) (d2 : ZMod 75) = dia i := by decide +kernel
theorem val11 : ∀ i, value (seed i) (d11_75 : ZMod 75) = (sign i : GaussianInt) := by decide +kernel

theorem commute (d : (ZMod 75)ˣ) (l : ℕ) [NeZero l] :
    Commute (diamondH h1 h0 d) (heckeH h1 h0 l) := by
  ext f : 1
  change diamondH h1 h0 d (heckeH h1 h0 l f) = heckeH h1 h0 l (diamondH h1 h0 d f)
  apply resH_injective h1
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 l d).eq _).symm

theorem action (i : Fin 17) (d : (ZMod 75)ˣ) :
    diamondH h1 h0 d (piece i) = emb (value (seed i) d) • piece i := by
  have hc : diamondH h1 h0 d (T2 (form (seed i))) = T2 (diamondH h1 h0 d (form (seed i))) :=
    LinearMap.congr_fun (commute d 2).eq _
  rw [piece, map_add, map_smul, map_smul, hc, diamond_form, map_smul, smul_add,
    smul_comm (emb (alpha i)), smul_comm (emb (beta i))]

theorem D2_piece (i : Fin 17) : D2 (piece i) = emb (dia i) • piece i := by
  rw [D2, action, val2]

theorem D11_piece (i : Fin 17) : D11 (piece i) = (sign i : ℂ) • piece i := by
  rw [D11, action, val11, map_intCast]

theorem pow_D2_piece (i : Fin 17) (n : ℕ) :
    (D2 ^ n) (piece i) = emb (dia i ^ n) • piece i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one, one_smul, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, D2_piece, smul_smul, ← map_mul, pow_succ]

def cf (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 75) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH h1)))

theorem cf_apply (m : ℕ) (f : SX) :
    cf m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

theorem cf_heckeH (l : ℕ) [NeZero l] (hl : l.Prime) (f : SX) (m : ℕ) :
    cf m (heckeH h1 h0 l f) = cf (l * m) f +
      if l ∣ m then (l : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 l (resH h1 f) : ℍ → ℂ)).coeff (m / l) else 0 := by
  rw [cf_apply, cf_apply]
  change (qExpansion 1 (resH h1 (heckeH h1 h0 l f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH h1 f : ℍ → ℂ)).coeff (l * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hl
    (resH h1 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

theorem cf_T2 (f : SX) (m : ℕ) :
    cf m (T2 f) = cf (2 * m) f + if 2 ∣ m then 2 * cf (m / 2) (D2 f) else 0 := by
  rw [T2, cf_heckeH 2 (by decide), diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 2 75)]
  have he : diamondOpCusp 2 d2 (resH h1 f) = resH h1 (D2 f) := (resH_diamondH _ _ _ _).symm
  unfold d2 at he
  rw [he]
  push_cast
  rfl

theorem cf_piece (i : Fin 17) (j : Fin 2) (k : Fin 5) :
    cf (nAt j k) (piece i) = emb (sample i j k) := by
  rw [piece, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sample,
    map_add, map_mul, map_mul, cf_apply, coeff_form, checkRaw]
  by_cases hb : beta i = 0
  · rw [hb, map_zero, zero_mul, zero_mul]
  rw [cf_T2, cf_apply, coeff_form, checkTwice i j k hb, map_add, apply_ite emb, map_zero]
  split
  · rename_i h
    rw [D2, diamond_form, val2, map_smul, smul_eq_mul, cf_apply, coeff_form, checkHalf i j k h,
      map_mul, map_mul, map_ofNat]
  · rfl

def probe (k : Fin 17) : SX →ₗ[ℂ] ℂ :=
  (cf (nAt 0 (place k))).comp (D2 ^ exponent k : Module.End ℂ SX)

theorem coordinates (i k : Fin 17) :
    probe k (piece i) = emb (chart i k) := by
  rw [probe, LinearMap.comp_apply, pow_D2_piece, map_smul, smul_eq_mul, cf_piece, chart, map_mul]

theorem coordinates11 (i k : Fin 17) :
    probe k (T11 (piece i)) = (eig i : ℂ) * probe k (piece i) := by
  have h := LinearMap.congr_fun ((commute d2 11).pow_left (exponent k)).eq (piece i)
  change (D2 ^ exponent k) (T11 (piece i)) = T11 ((D2 ^ exponent k) (piece i)) at h
  have hn : ∀ j, ¬ 11 ∣ nAt 0 j := by decide
  have he : ∀ j, 11 * nAt 0 j = nAt 1 j := by decide
  rw [coordinates, probe, LinearMap.comp_apply, h, pow_D2_piece, map_smul, map_smul, smul_eq_mul,
    T11, cf_heckeH 11 (by decide), ite_eq_right (hn _), add_zero, he, cf_piece, atEleven,
    chart, map_mul, map_mul, map_intCast]
  ring

end Paper60.Lemma82.Chart75
