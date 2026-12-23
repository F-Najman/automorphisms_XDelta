import Check69Action
import Check69Reduction
import CheckTable1Row32

/-! # The automorphism group of X₀(69) and Table 1, index 32

The two rational place counts force a 2-group. A degree-four quotient
with disjoint branch sets of sizes four and six excludes every proper
2-group extension of its deck group. -/

set_option autoImplicit false

namespace Paper60.OpusBases.X69

/-- All four automorphisms of the compact analytic X₀(69) are modular. -/
theorem full69 : X0Batch.Full 69 7 4 := by
  have he : Nat.card Aut69 = Nat.card (Analytic.Aut (gammaDelta 69 ⊤)) :=
    (X0Batch.card_aut_eq_card_fieldAut (N := 69)).symm
  apply full69_of_counts <;> rw [he]
  · exact Paper60.X69.P17.order_dvd
  · exact Paper60.X69.P41.order_dvd

end Paper60.OpusBases.X69

namespace Paper60.X0Aut
open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

/-- The same classification on the geometric Fourier function field. -/
theorem X0_69_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 69 ⊤
    genusFF Qb K = 7 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 69 ⊤ ι a :=
  ⟨(Specialization.genusFF_eq_analyticGenus 69 ⊤).trans OpusBases.X69.full69.1,
    (card_fourierAut_eq_analytic 69 ⊤ X69.P17.genus_ge).trans OpusBases.X69.full69.2.1,
    (fourier_all_modular_iff 69 ⊤ ι X69.P17.genus_ge).mpr OpusBases.X69.full69.2.2⟩

end Paper60.X0Aut

namespace Paper60.OpusFour

/-- The genus-13 double cover for Δ = ⟨−1, 44⟩ has eight automorphisms, all modular. -/
theorem table1_row32_full_aut :
    let r := NormalizerLean.Table1.entries (32 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 13 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  table1_row32_full_aut_of_base OpusBases.X69.full69.2.2

open ModularCurve AlgebraicCurve OggPort

/-- The order and modularity on the Fourier field of the exact Table 1 subgroup. -/
theorem table1_row32_fourier_full_aut (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    let r := NormalizerLean.Table1.entries (32 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    genusFF (AlgebraicClosure ℚ) K = 13 ∧
      Nat.card (K ≃ₐ[AlgebraicClosure ℚ] K) = 8 ∧
      ∀ a : K ≃ₐ[AlgebraicClosure ℚ] K, IsFourierModular r.level r.subgroup ι a := by
  let r := NormalizerLean.Table1.entries (32 : Fin 42)
  have : NeZero r.level := ⟨r.level_ne_zero⟩
  have hg : 2 ≤ Analytic.genus (gammaDelta r.level r.subgroup) :=
    le_trans (by decide : 2 ≤ 13) table1_row32_full_aut.1.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus r.level r.subgroup).trans table1_row32_full_aut.1,
    (card_fourierAut_eq_analytic r.level r.subgroup hg).trans table1_row32_full_aut.2.1,
    (fourier_all_modular_iff r.level r.subgroup ι hg).mpr table1_row32_full_aut.2.2⟩

end Paper60.OpusFour

#print axioms Paper60.OpusBases.X69.full69
#print axioms Paper60.X0Aut.X0_69_fourier_full_aut
#print axioms Paper60.OpusFour.table1_row32_full_aut
#print axioms Paper60.OpusFour.table1_row32_fourier_full_aut
