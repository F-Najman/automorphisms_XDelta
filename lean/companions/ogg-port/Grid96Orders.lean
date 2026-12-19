import CheckRow96
import Paper60.X0Aut.Grid96.Result

/-! The exact level-96 orders on the base and on the double cover
at zero-based Table 1 index 37. The arithmetic conclusions refer to
the Fourier fields over the algebraic closure of ℚ. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60
open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

theorem X0_96_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 96 ⊤
    genusFF Qb K = 9 ∧ Nat.card (K ≃ₐ[Qb] K) = 64 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 96 ⊤ ι a := by
  obtain ⟨hg,hc,hm⟩ := X0Aut.X0_96_full_aut
  have h2 : 2 ≤ Analytic.genus (gammaDelta 96 ⊤) := (by decide : 2 ≤ 9).trans hg.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus 96 ⊤).trans hg,
    (card_fourierAut_eq_analytic 96 ⊤ h2).trans hc,
    (fourier_all_modular_iff 96 ⊤ ι h2).mpr hm⟩

theorem table1_row37_genus_full_aut :
    let r := NormalizerLean.Table1.entries (37 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 17 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 128 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  table1_row37_genus_full_aut_of_base X0Aut.X0_96_full_aut.2.2

theorem table1_row37_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let r := NormalizerLean.Table1.entries (37 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    genusFF Qb K = 17 ∧ Nat.card (K ≃ₐ[Qb] K) = 128 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular r.level r.subgroup ι a :=
  table1_row37_fourier_of_bound ι
    (lt_of_eq_of_lt (X0_96_fourier_full_aut ι).2.1 (by decide : 64 < 128))

#print axioms X0Aut.X0_96_full_aut
#print axioms X0_96_fourier_full_aut
#print axioms table1_row37_genus_full_aut
#print axioms table1_row37_fourier_full_aut

end Paper60
