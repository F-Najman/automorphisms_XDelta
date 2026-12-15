import CheckFourierClassification
import Paper60.X0Aut.Level48

/-! Arithmetic counts for the two X₀ bases in the level 48 and 72 descent arguments. -/
set_option autoImplicit false

namespace Paper60.X0Aut
open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

private theorem to_fourier (N : ℕ) [NeZero N] (g m : ℕ) (ι : Qb →ₐ[ℚ] ℂ)
    (hg : 2 ≤ g) (h : Analytic.genus (gammaDelta N ⊤) = g ∧
      Nat.card (Analytic.Aut (gammaDelta N ⊤)) = m ∧
      ∀ u : Analytic.Aut (gammaDelta N ⊤), Analytic.IsModular u) :
    let K := xHFunctionFieldBar N ⊤
    genusFF Qb K = g ∧ Nat.card (K ≃ₐ[Qb] K) = m ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular N ⊤ ι a := by
  have h2 := hg.trans h.1.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus N ⊤).trans h.1,
    (card_fourierAut_eq_analytic N ⊤ h2).trans h.2.1,
    (fourier_all_modular_iff N ⊤ ι h2).mpr h.2.2⟩

theorem X0_48_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 48 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 48 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 48 ⊤ ι a :=
  to_fourier 48 3 48 ι (by decide) X0_48_full_aut

theorem X0_72_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 72 ⊤
    genusFF Qb K = 5 ∧ Nat.card (K ≃ₐ[Qb] K) = 96 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 72 ⊤ ι a :=
  to_fourier 72 5 96 ι (by decide) X0_72_full_aut

#print axioms X0_48_fourier_full_aut
#print axioms X0_72_fourier_full_aut
end Paper60.X0Aut
