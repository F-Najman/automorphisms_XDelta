import Check120Reduction
import CheckOpusFourHecke
import Paper60.X0Batch.Basic

/-! # The automorphism group of X₀(120) and Table 1, index 38

The point counts at 127 and 149 leave the single order 32 among the
fifteen candidates. Descent along the unramified double cover then
gives the order and classification at Table 1 index 38. -/

set_option autoImplicit false

namespace Paper60.X120

/-- All 32 automorphisms of the compact analytic X₀(120) are modular. -/
theorem full120 : X0Batch.Full 120 17 32 := by
  apply X0Batch.full_of_card_eq OpusFour.Unramified120.base_genus (by decide)
    OpusFour.TgapBases.modular120
  have hm := OpusFour.TgapBases.X0_120
  have hd : Nat.card (Analytic.Aut (gammaDelta 120 ⊤)) ∣ 224 :=
    Nat.dvd_gcd P127.order_dvd P149.order_dvd
  generalize Nat.card (Analytic.Aut (gammaDelta 120 ⊤)) = n at hd hm ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst n <;> first | rfl | exact absurd hd (by decide)

end Paper60.X120

namespace Paper60.X0Aut
open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

/-- The same classification on the geometric Fourier function field. -/
theorem X0_120_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 120 ⊤
    genusFF Qb K = 17 ∧ Nat.card (K ≃ₐ[Qb] K) = 32 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 120 ⊤ ι a :=
  ⟨(Specialization.genusFF_eq_analyticGenus 120 ⊤).trans X120.full120.1,
    (card_fourierAut_eq_analytic 120 ⊤ X120.P127.genus_ge).trans X120.full120.2.1,
    (fourier_all_modular_iff 120 ⊤ ι X120.P127.genus_ge).mpr X120.full120.2.2⟩

end Paper60.X0Aut

namespace Paper60

/-- The genus-33 double cover for Δ = ⟨−1, 7, 71, 61⟩ has 64 automorphisms, all modular. -/
theorem table1_row38_genus_full_aut :
    let r := NormalizerLean.Table1.entries (38 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 33 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 64 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  table1_row38_genus_full_aut_of_base X120.full120.2.2

open ModularCurve AlgebraicCurve OggPort

/-- The order and modularity on the Fourier field of the exact Table 1 subgroup. -/
theorem table1_row38_fourier_full_aut (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    let r := NormalizerLean.Table1.entries (38 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    genusFF (AlgebraicClosure ℚ) K = 33 ∧
      Nat.card (K ≃ₐ[AlgebraicClosure ℚ] K) = 64 ∧
      ∀ a : K ≃ₐ[AlgebraicClosure ℚ] K, IsFourierModular r.level r.subgroup ι a := by
  let r := NormalizerLean.Table1.entries (38 : Fin 42)
  have : NeZero r.level := ⟨r.level_ne_zero⟩
  have hg : 2 ≤ Analytic.genus (gammaDelta r.level r.subgroup) :=
    le_trans (by decide : 2 ≤ 33) table1_row38_genus_full_aut.1.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus r.level r.subgroup).trans table1_row38_genus_full_aut.1,
    (card_fourierAut_eq_analytic r.level r.subgroup hg).trans table1_row38_genus_full_aut.2.1,
    (fourier_all_modular_iff r.level r.subgroup ι hg).mpr table1_row38_genus_full_aut.2.2⟩

end Paper60

#print axioms Paper60.X120.full120
#print axioms Paper60.X0Aut.X0_120_fourier_full_aut
#print axioms Paper60.table1_row38_genus_full_aut
#print axioms Paper60.table1_row38_fourier_full_aut
