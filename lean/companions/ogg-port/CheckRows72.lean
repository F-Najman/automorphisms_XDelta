import CheckDiamondRealization
import Paper60.Table1Row33.Assembly
import Paper60.Row72Hecke.Assembly

/-! Specialize the arithmetic comparison to the indicated Table 1 covers.
The indices refer to the zero-based Lean table. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60
open OggPort.DiamondCompare Polynomial

open Table1Row33 in
theorem table1_row33_genus_full_aut :
    let r := NormalizerLean.Table1.entries (33 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 13 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 48 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 72 Da) := by
    exact le_trans (by decide : 2 ≤ 13) Table1Row33.L72b.genus_H.ge
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T37X ((X - 6) * (X + 10) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_sub, map_ofNat, aeval_X]
    exact T37X_plus
  have hminus : ∀ f : SX, delta f = -f → Polynomial.aeval T37X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    exact T37X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Table1Row33.L72b.neg_one_mem_Da Da_le_Db d37
      d37_mem_Db d37_not_mem_Da
      (by decide : Nat.Prime 37) (by decide) (by decide) true (by rfl)
      ((X - 6) * (X + 10)) (X) delta_sq hplus hminus
  simp only [map_mul, map_add, map_sub, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  exact row33_of_frobenius_realization G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

#print axioms table1_row33_genus_full_aut

open Row72Hecke in
theorem table1_row34_genus_full_aut :
    let r := NormalizerLean.Table1.entries (34 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 25 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 96 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 72 Da) := by
    exact le_trans (by decide : 2 ≤ 25) Row72Hecke.L72a.genus_H.ge
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T37X ((X - 6) * (X + 10) * (X - 2) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_sub, map_ofNat, aeval_X]
    exact T37X_plus
  have hminus : ∀ f : SX, delta f = -f → Polynomial.aeval T37X (X * (X ^ 2 + 64) : Polynomial ℤ) f = 0 := by
    simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X]
    exact T37X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Row72Hecke.L72a.neg_one_mem_Da Da_le_Db d37
      d37_mem_Db d37_not_mem_Da
      (by decide : Nat.Prime 37) (by decide) (by decide) true (by rfl)
      ((X - 6) * (X + 10) * (X - 2)) (X * (X ^ 2 + 64)) delta_sq hplus hminus
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  exact row34_of_frobenius_realization G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

#print axioms table1_row34_genus_full_aut

end Paper60
