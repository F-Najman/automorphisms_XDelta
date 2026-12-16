import CheckDiamondRealization
import Paper60.OpusFour.Row15.Assembly
import Paper60.OpusFour.Row18.Assembly
import Paper60.OpusFour.Row28.Assembly
import Paper60.OpusFour.Row29.Assembly
import Paper60.OpusFour.Row38.Assembly

/-! Transfer the Hecke polynomials on the two diamond eigenspaces to the
2-adic Tate module. Centrality and descent are unconditional. Exact
orders here require modularity of every automorphism of the base. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60
open OggPort.DiamondCompare Polynomial OpusFour ClaudeWork.DescentModular

open OpusFour.Row15 in
theorem table1_row15_central (u : Analytic.Aut (gammaDelta 40 Da)) :
    Commute u deck7 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 40 Da) :=
    (by decide : 2 ≤ 7).trans Ramified40.genus_H.ge
  have hplus : ∀ f : SX, delta f = f →
      aeval T13X (X ^ 2 - 4 : Polynomial ℤ) f = 0 := by
    simp only [map_sub, map_pow, map_ofNat, aeval_X]
    intro f hf
    rw [LinearMap.sub_apply, pow_two, mul_apply_eq_comp, T13X_plus f hf]
    change (4 : ℂ) • f - ((4 : ℕ) : Module.End ℂ SX) f = 0
    rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, sub_self]
  have hminus : ∀ f : SX, delta f = -f →
      aeval T13X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    exact T13X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Ramified40.neg_one_mem_Da Da_le_Db d7 d7_mem_Db d7_not_mem_Da
      (by decide : Nat.Prime 13) (by decide) (by decide) false
      (Ramified40.mem_Da_iff.mpr (by decide +kernel))
      (X ^ 2 - 4) (X) delta_sq hplus hminus
  simp only [map_sub, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  obtain rfl := deck_eq ha ha1
  exact Separation.row15_commute G H D ρ σ deck7 hf heq hGH hGD hHD hq hD hQ hP (Or.inl hρ) u

open OpusFour.Row15 in
theorem table1_row15_descends (u : Analytic.Aut (gammaDelta 40 Da)) :
    ∃ v : Analytic.Aut (gammaDelta 40 ⊤), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) :=
  descends_of_commute u (table1_row15_central u)

open OpusFour.Row15 in
theorem table1_row15_genus_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 40 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (15 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 7 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  exact row15_of_commute hbase table1_row15_central

open OpusFour.Row18 in
theorem table1_row18_central (u : Analytic.Aut (gammaDelta 42 Da)) :
    Commute u deck11 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 42 Da) :=
    (by decide : 2 ≤ 9).trans Unramified42.genus_H.ge
  have hplus : ∀ f : SX, delta f = f →
      aeval T5X (X * (X + 2) : Polynomial ℤ) f = 0 := by
    simp only [map_add, map_mul, map_ofNat, aeval_X]
    exact T5X_plus
  have hminus : ∀ f : SX, delta f = -f →
      aeval T5X (X ^ 2 - 6 : Polynomial ℤ) f = 0 := by
    simp only [map_sub, map_pow, map_ofNat, aeval_X]
    exact T5X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Unramified42.neg_one_mem_Da Da_le_Db d11 d11_mem_Db d11_not_mem_Da
      (by decide : Nat.Prime 5) (by decide) (by decide) false
      (Unramified42.mem_Da_iff.mpr (by decide +kernel))
      (X * (X + 2)) (X ^ 2 - 6) delta_sq hplus hminus
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  obtain rfl := deck_eq ha ha1
  exact Separation.row18_commute G H D ρ σ deck11 hf heq hGH hGD hHD hq hD hQ hP (Or.inl hρ) u

open OpusFour.Row18 in
theorem table1_row18_descends (u : Analytic.Aut (gammaDelta 42 Da)) :
    ∃ v : Analytic.Aut (gammaDelta 42 ⊤), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) :=
  descends_of_commute u (table1_row18_central u)

open OpusFour.Row18 in
theorem table1_row18_genus_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 42 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (18 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 16 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  exact row18_of_commute hbase table1_row18_central

open OpusFour.Row28 in
theorem table1_row28_central (u : Analytic.Aut (gammaDelta 56 Da)) :
    Commute u deck5 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 56 Da) :=
    (by decide : 2 ≤ 9).trans Unramified56.genus_H.ge
  have hplus : ∀ f : SX, delta f = f →
      aeval T19X ((X - 8) * (X ^ 2 - 4) : Polynomial ℤ) f = 0 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    exact T19X_plus
  have hminus : ∀ f : SX, delta f = -f →
      aeval T19X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    exact T19X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Unramified56.neg_one_mem_Da Da_le_Db d5 d5_mem_Db d5_not_mem_Da
      (by decide : Nat.Prime 19) (by decide) (by decide) false
      (Unramified56.mem_Da_iff.mpr (by decide +kernel))
      ((X - 8) * (X ^ 2 - 4)) (X) delta_sq hplus hminus
  simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  obtain rfl := deck_eq ha ha1
  exact Separation.row28_commute G H D ρ σ deck5 hf heq hGH hGD hHD hq hD hQ hP (Or.inl hρ) u

open OpusFour.Row28 in
theorem table1_row28_descends (u : Analytic.Aut (gammaDelta 56 Da)) :
    ∃ v : Analytic.Aut (gammaDelta 56 ⊤), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) :=
  descends_of_commute u (table1_row28_central u)

open OpusFour.Row28 in
theorem table1_row28_genus_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 56 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (28 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 32 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  exact row28_of_commute hbase table1_row28_central

open OpusFour.Row29 in
theorem table1_row29_central (u : Analytic.Aut (gammaDelta 60 Da)) :
    Commute u deck13 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 60 Da) :=
    (by decide : 2 ≤ 15).trans X0Batch.Ramified60.genus_H.ge
  have hplus : ∀ f : SX, delta f = f →
      aeval T13X (X ^ 2 - 4 : Polynomial ℤ) f = 0 := by
    simp only [map_sub, map_pow, map_ofNat, aeval_X]
    intro f hf
    rw [LinearMap.sub_apply, pow_two, mul_apply_eq_comp, T13X_plus f hf]
    change (4 : ℂ) • f - ((4 : ℕ) : Module.End ℂ SX) f = 0
    rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, sub_self]
  have hminus : ∀ f : SX, delta f = -f →
      aeval T13X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    exact T13X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg X0Batch.Ramified60.neg_one_mem_Da Da_le_Db d13 d13_mem_Db d13_not_mem_Da
      (by decide : Nat.Prime 13) (by decide) (by decide) true rfl
      (X ^ 2 - 4) (X) delta_sq hplus hminus
  simp only [map_sub, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  obtain rfl := deck_eq ha ha1
  exact Separation.row29_commute G H D ρ σ deck13 hf heq hGH hGD hHD hq hD hQ hP (Or.inl hρ) u

open OpusFour.Row29 in
theorem table1_row29_descends (u : Analytic.Aut (gammaDelta 60 Da)) :
    ∃ v : Analytic.Aut (gammaDelta 60 ⊤), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) :=
  descends_of_commute u (table1_row29_central u)

open OpusFour.Row29 in
theorem table1_row29_genus_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 60 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (29 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 15 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 16 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  exact row29_of_commute hbase table1_row29_central

open OpusFour.Row38 in
theorem table1_row38_central (u : Analytic.Aut (gammaDelta 120 Da)) :
    Commute u deck13 := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 120 Da) :=
    (by decide : 2 ≤ 33).trans Unramified120.genus_H.ge
  have hplus : ∀ f : SX, delta f = f →
      aeval T13X ((X ^ 2 - 4) * (X ^ 2 - 36) : Polynomial ℤ) f = 0 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    exact T13X_plus
  have hminus : ∀ f : SX, delta f = -f →
      aeval T13X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    exact T13X_minus
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Unramified120.neg_one_mem_Da Da_le_Db d13 d13_mem_Db d13_not_mem_Da
      (by decide : Nat.Prime 13) (by decide) (by decide) true rfl
      ((X ^ 2 - 4) * (X ^ 2 - 36)) (X) delta_sq hplus hminus
  simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  obtain rfl := deck_eq ha ha1
  exact Separation.row38_commute G H D ρ σ deck13 hf heq hGH hGD hHD hq hD hQ hP (Or.inl hρ) u

open OpusFour.Row38 in
theorem table1_row38_descends (u : Analytic.Aut (gammaDelta 120 Da)) :
    ∃ v : Analytic.Aut (gammaDelta 120 ⊤), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) :=
  descends_of_commute u (table1_row38_central u)

open OpusFour.Row38 in
theorem table1_row38_genus_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 120 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (38 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 33 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 64 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  exact row38_of_commute hbase table1_row38_central

#print axioms table1_row15_central
#print axioms table1_row15_descends
#print axioms table1_row15_genus_full_aut_of_base
#print axioms table1_row18_central
#print axioms table1_row18_descends
#print axioms table1_row18_genus_full_aut_of_base
#print axioms table1_row28_central
#print axioms table1_row28_descends
#print axioms table1_row28_genus_full_aut_of_base
#print axioms table1_row29_central
#print axioms table1_row29_descends
#print axioms table1_row29_genus_full_aut_of_base
#print axioms table1_row38_central
#print axioms table1_row38_descends
#print axioms table1_row38_genus_full_aut_of_base

end Paper60
