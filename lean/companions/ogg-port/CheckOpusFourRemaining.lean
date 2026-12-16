import Paper60.OpusBases.L28Full
import Paper60.OpusBases.After56.W26Full
import CheckDiamondRealization
import Paper60.OpusFour.Row4Assembly
import Paper60.OpusFour.Row7Assembly
import Paper60.OpusFour.Row19Assembly
import Paper60.OpusFour.Row32.Assembly

/-! The four remaining Frobenius arguments with explicit cusp-space
inputs. At level 28 the base theorem leaves only the cusp tests.
The other three rows also require base modularity. All Tate, equivariance and deck conditions are supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60.OpusFour
open IndependentWork.HeckeInclusion OggPort.DiamondCompare Polynomial
open CongruenceSubgroup

/-- Two polynomial tests on the actual weight-two cusp space. -/
def CuspTests (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (d : (ZMod N)ˣ) (p : ℕ) [NeZero p] (P Q : Polynomial ℤ) : Prop :=
  let D := diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d
  let T := heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p
  (∀ f, D f = f → aeval T P f = 0) ∧ (∀ f, D f = -f → aeval T Q f = 0)

theorem row4_of_cusp_tests
    (hbase : ∀ a : Analytic.Aut (gammaDelta 26 ⊤), Analytic.IsModular a)
    (ht : CuspTests 26 Ramified26.Da Row4.u11 11
      ((X - 6) * (X + 2)) (X)) :
    let r := NormalizerLean.Table1.entries (4 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg := (by decide : 2 ≤ 4).trans Ramified26.genus_H.ge
  have hs := diamond_square 26 Ramified26.Da Row4.u11
    (Ramified26.mem_Da_iff.mpr (by decide +kernel))
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Ramified26.neg_one_mem_Da le_top Row4.u11 (Subgroup.mem_top _) Row4.u11_not_mem
      (by decide : Nat.Prime 11) (by decide) (by decide) true rfl
      ((X - 6) * (X + 2)) (X) hs ht.1 ht.2
  simp only [map_mul, map_sub, map_add, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  exact Row4.row4_of_frobenius_realization hbase G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

/-- The base X₀(26) of row 4 is settled by `OpusBases.After56.W26.X0_26_full_aut`, so only the
two Hecke tests at 11 remain. -/
theorem row4_of_hecke_tests
    (ht : CuspTests 26 Ramified26.Da Row4.u11 11 ((X - 6) * (X + 2)) X) :
    let r := NormalizerLean.Table1.entries (4 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  row4_of_cusp_tests OpusBases.After56.W26.X0_26_full_aut.2.2 ht

theorem row7_of_cusp_tests
    (hbase : ∀ a : Analytic.Aut (gammaDelta 28 ⊤), Analytic.IsModular a)
    (ht : CuspTests 28 Ramified28.Da Row7.u5 3
      (X + 2) (X)) :
    let r := NormalizerLean.Table1.entries (7 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg := (by decide : 2 ≤ 4).trans Ramified28.genus_H.ge
  have hs := diamond_square 28 Ramified28.Da Row7.u5
    (Ramified28.mem_Da_iff.mpr (by decide +kernel))
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Ramified28.neg_one_mem_Da le_top Row7.u5 (Subgroup.mem_top _) Row7.u5_not_mem
      (by decide : Nat.Prime 3) (by decide) (by decide) false
      (Ramified28.mem_Da_iff.mpr (by decide +kernel))
      (X + 2) (X) hs ht.1 ht.2
  simp only [map_add, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  exact Row7.row7_of_frobenius_realization hbase G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

/-- All base, Tate and descent inputs for row 7 are now discharged. -/
theorem row7_of_hecke_tests
    (ht : CuspTests 28 Ramified28.Da Row7.u5 3 (X + 2) X) :
    let r := NormalizerLean.Table1.entries (7 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  row7_of_cusp_tests OpusBases.L28.X0_28_full_aut.2.2 ht

theorem row19_of_cusp_tests
    (hbase : ∀ a : Analytic.Aut (gammaDelta 44 ⊤), Analytic.IsModular a)
    (ht : CuspTests 44 Ramified44.Da Row19.u3 3
      ((X - 1) * (X + 1)) (X ^ 2 + 3)) :
    let r := NormalizerLean.Table1.entries (19 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 8 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg := (by decide : 2 ≤ 8).trans Ramified44.genus_H.ge
  have hs := diamond_square 44 Ramified44.Da Row19.u3
    (Ramified44.mem_Da_iff.mpr (by decide +kernel))
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg Ramified44.neg_one_mem_Da le_top Row19.u3 (Subgroup.mem_top _) Row19.u3_not_mem
      (by decide : Nat.Prime 3) (by decide) (by decide) true rfl
      ((X - 1) * (X + 1)) (X ^ 2 + 3) hs ht.1 ht.2
  simp only [map_mul, map_sub, map_one, map_add, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [ite_true, Nat.cast_ofNat] at hq
  exact Row19.row19_of_frobenius_realization hbase G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

theorem row32_of_cusp_tests
    (hbase : ∀ a : Analytic.Aut (gammaDelta 69 ⊤), Analytic.IsModular a)
    (ht : CuspTests 69 X0Batch.Cover69.Da Row32.d2 11
      ((X - 4) * (X ^ 2 + 6 * X + 4)) (X)) :
    let r := NormalizerLean.Table1.entries (32 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 13 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg := (by decide : 2 ≤ 13).trans X0Batch.Cover69.genus_H.ge
  have hs := diamond_square 69 X0Batch.Cover69.Da Row32.d2
    (X0Batch.Cover69.mem_Da_iff.mpr (by decide +kernel))
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg X0Batch.Cover69.neg_one_mem_Da le_top Row32.d2 (Subgroup.mem_top _) Row32.d2_not_mem_Da
      (by decide : Nat.Prime 11) (by decide) (by decide) false
      (X0Batch.Cover69.mem_Da_iff.mpr (by decide +kernel))
      ((X - 4) * (X ^ 2 + 6 * X + 4)) (X) hs ht.1 ht.2
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  exact Row32.row32_of_frobenius_realization hbase G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ

#print axioms row4_of_cusp_tests
#print axioms row4_of_hecke_tests
#print axioms row7_of_cusp_tests
#print axioms row7_of_hecke_tests
#print axioms row19_of_cusp_tests
#print axioms row32_of_cusp_tests

end Paper60.OpusFour
