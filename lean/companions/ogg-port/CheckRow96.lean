import Paper60.X0Aut.Exclude320
import CheckDiamondRealization
import CheckFourierClassification
import Paper60.X0Aut.Level96
import Paper60.Row96Hecke.Assembly

/-! Specialize the arithmetic comparison to the indicated Table 1 covers.
The indices refer to the zero-based Lean table. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60
open OggPort.DiamondCompare Polynomial

open Row96Hecke in
theorem table1_row37_genus_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 96 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (37 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 17 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 128 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 96 Da) := by
    exact le_trans (by decide : 2 ≤ 17) NearHurwitzWork.L96.genus_H.ge
  have hplus : ∀ f : SX, delta f = f → Polynomial.aeval T5X (X ^ 2 - 4 : Polynomial ℤ) f = 0 := by
    simp only [map_sub, map_pow, map_ofNat, aeval_X]
    exact T5X_sq_sub_four
  have hminus : ∀ f : SX, delta f = -f → Polynomial.aeval T5X (X : Polynomial ℤ) f = 0 := by
    simp only [aeval_X]
    exact T5X_minus
  have hs : delta ^ 2 = 1 := diamond_square 96 Da d7
    (NearHurwitzWork.L96.mem_D96_iff.mpr (by decide +kernel))
  obtain ⟨G, H, D, ρ, σ, a, hf, heq, hGH, hGD, hHD, hq, hD, hP, hQ, ha, ha1, hρ⟩ :=
    realize hg NearHurwitzWork.L96.neg_one_mem_D96 Da_le_Db d7
      (Subgroup.mem_top _) seven_not_mem_Da_five_mem_Da.1
      (by decide : Nat.Prime 5) (by decide) (by decide) false seven_not_mem_Da_five_mem_Da.2
      (X ^ 2 - 4) (X) hs hplus hminus
  simp only [map_sub, map_pow, map_ofNat, aeval_X] at hP hQ
  simp only [Bool.false_eq_true, ite_false, Nat.cast_ofNat, mul_one] at hq
  refine ⟨NearHurwitzWork.L96.genus_H, ?_⟩
  exact row37_of_frobenius_realization G H D ρ σ hf heq hGH hGD hHD hq hD hP hQ ha ha1 hρ hbase

open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

/-- The only possible geometric orders for the genus-nine base. -/
theorem X0_96_fourier_candidates :
    let K := xHFunctionFieldBar 96 ⊤
    genusFF Qb K = 9 ∧
      Nat.card (K ≃ₐ[Qb] K) ∈ ({64, 192} : Finset ℕ) := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 96 ⊤) :=
    (by decide : 2 ≤ 9).trans Row96Hecke.base_genus.ge
  refine ⟨(Specialization.genusFF_eq_analyticGenus 96 ⊤).trans Row96Hecke.base_genus, ?_⟩
  rw [card_fourierAut_eq_analytic 96 ⊤ hg]
  simpa only [Finset.mem_insert, Finset.mem_singleton] using X0Aut.L96.final_pair

/-- A strict upper bound on the base suffices on the arithmetic Fourier
fields. This bound is still an open input. -/
theorem table1_row37_fourier_of_bound (ι : Qb →ₐ[ℚ] ℂ)
    (hb : Nat.card (xHFunctionFieldBar 96 ⊤ ≃ₐ[Qb] xHFunctionFieldBar 96 ⊤) < 128) :
    let r := NormalizerLean.Table1.entries (37 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    genusFF Qb K = 17 ∧ Nat.card (K ≃ₐ[Qb] K) = 128 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular r.level r.subgroup ι a := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 96 ⊤) :=
    (by decide : 2 ≤ 9).trans Row96Hecke.base_genus.ge
  rw [card_fourierAut_eq_analytic 96 ⊤ hg] at hb
  obtain ⟨hg', hc, hm⟩ := table1_row37_genus_full_aut_of_base (X0Aut.L96.all_modular_iff.mpr hb)
  have h2 : 2 ≤ Analytic.genus (gammaDelta 96 Row96Hecke.Da) :=
    (by decide : 2 ≤ 17).trans hg'.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus 96 Row96Hecke.Da).trans hg',
    (card_fourierAut_eq_analytic 96 Row96Hecke.Da h2).trans hc,
    (fourier_all_modular_iff 96 Row96Hecke.Da ι h2).mpr hm⟩

#print axioms X0_96_fourier_candidates
#print axioms table1_row37_fourier_of_bound
#print axioms table1_row37_genus_full_aut_of_base

end Paper60
