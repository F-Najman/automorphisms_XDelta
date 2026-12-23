import CheckDiamondRealization
import Paper60.Table1Row21.Assembly
import Paper60.Table1Row22.Assembly
import Paper60.Row48Hecke.Assembly

/-! Specialize the arithmetic comparison to the indicated Table 1 covers.
The indices refer to the zero-based Lean table. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60
open OggPort.DiamondCompare Polynomial

open Table1Row21 in
theorem table1_row21_genus_full_aut :
    let r := NormalizerLean.Table1.entries (21 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 7 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 32 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 48 Da) := by
    exact le_trans (by decide : 2 ≤ 7) Table1Row21.L48.genus_H.ge
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T5X (X + 2 : Polynomial ℤ) f = 0 := by
    simp only [map_add, map_ofNat, aeval_X]
    intro f hf
    rw [LinearMap.add_apply, T5X_plus f hf]
    change (-2 : ℂ) • f + ((2 : ℕ) : Module.End ℂ SX) f = 0
    rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, ← add_smul]
    norm_num
  have hminus : ∀ f : SX, delta f = -f → Polynomial.aeval T5X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    intro f hf
    rw [T5X_minus f hf, zero_smul]
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Table1Row21.L48.neg_one_mem_Da Da_le_Db d13
      d13_mem_Db d13_not_mem_Da
      (by decide : Nat.Prime 5) (by decide) (by decide) false (L48.mem_Da_iff.mpr (by decide +kernel))
      (X + 2) (X) delta_sq hplus hminus
  simp only [map_add, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  exact row21_of_frobenius_realization G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

#print axioms table1_row21_genus_full_aut

open Table1Row22 in
theorem table1_row22_genus_full_aut :
    let r := NormalizerLean.Table1.entries (22 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 7 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 32 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 48 Da) := by
    exact le_trans (by decide : 2 ≤ 7) Table1Row22.L48.genus_H.ge
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T7X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    intro f hf
    rw [T7X_plus f hf, zero_smul]
  have hminus : ∀ f : SX, delta f = -f → Polynomial.aeval T7X (X + 2 : Polynomial ℤ) f = 0 := by
    simp only [map_add, map_ofNat, aeval_X]
    intro f hf
    rw [LinearMap.add_apply, T7X_minus f hf]
    change (-2 : ℂ) • f + ((2 : ℕ) : Module.End ℂ SX) f = 0
    rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, ← add_smul]
    norm_num
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Table1Row22.L48.neg_one_mem_Da Da_le_Db d13
      d13_mem_Db d13_not_mem_Da
      (by decide : Nat.Prime 7) (by decide) (by decide) false (L48.mem_Da_iff.mpr (by decide +kernel))
      (X) (X + 2) delta_sq hplus hminus
  simp only [map_add, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  exact row22_of_frobenius_realization G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

#print axioms table1_row22_genus_full_aut

open Row48Hecke in
theorem table1_row23_genus_full_aut :
    let r := NormalizerLean.Table1.entries (23 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 13 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 64 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 48 Da) := by
    exact le_trans (by decide : 2 ≤ 13) Row48Hecke.L48a.genus_H.ge
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T13X (X + 2 : Polynomial ℤ) f = 0 := by
    simp only [map_add, map_ofNat, aeval_X]
    exact T13X_add_two
  have hminus : ∀ f : SX, delta f = -f → Polynomial.aeval T13X (X * (X ^ 2 + 16) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X]
    exact T13X_cube
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Row48Hecke.L48a.neg_one_mem_Da Da_le_Db d13
      d13_mem_Db d13_not_mem_Da
      (by decide : Nat.Prime 13) (by decide) (by decide) true (by rfl)
      (X + 2) (X * (X ^ 2 + 16)) delta_sq hplus hminus
  simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  exact row23_of_frobenius_realization G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

#print axioms table1_row23_genus_full_aut

end Paper60
