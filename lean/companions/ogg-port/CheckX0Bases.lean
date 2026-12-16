import CheckFourierClassification
import Paper60.X0Aut.Level48
import Paper60.X0Batch.Level64
import Paper60.X0Batch.Section8a

/-! Arithmetic counts for the ordinary X₀ curves of Section 8(a). -/
set_option autoImplicit false

namespace Paper60.X0Aut
open ModularCurve AlgebraicCurve OggPort X0Batch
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

theorem X0_64_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 64 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 96 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 64 ⊤ ι a :=
  to_fourier 64 3 96 ι (by decide) X0_64_full_aut

theorem X0_144_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 144 ⊤
    genusFF Qb K = 13 ∧ Nat.card (K ≃ₐ[Qb] K) = 288 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 144 ⊤ ι a :=
  to_fourier 144 13 288 ι (by decide) X0_144_full_aut

/-- Order 384 is still a possibility on the arithmetic field, just as on the
compact analytic curve. -/
theorem X0_128_fourier_candidates (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 128 ⊤
    let G := K ≃ₐ[Qb] K
    genusFF Qb K = 9 ∧ (Nat.card G = 128 ∨ Nat.card G = 384) ∧
      ((∀ a : G, IsFourierModular 128 ⊤ ι a) ↔ Nat.card G = 128) := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 128 ⊤) := by rw [genus128]; decide
  dsimp only
  rw [Specialization.genusFF_eq_analyticGenus, card_fourierAut_eq_analytic 128 ⊤ hg,
    fourier_all_modular_iff 128 ⊤ ι hg]
  exact ⟨genus128, X0_128_candidates, X0_128_all_modular_iff⟩

/-- On each of the 37 ordinary curves the arithmetic genus and modular order
are the listed ones. A nonmodular automorphism forces at least twice that order. -/
theorem section8a_fourier (ι : Qb →ₐ[ℚ] ℂ) (r : X0Row) (hr : r ∈ section8a) :
    letI : NeZero r.N := ⟨r.pos.ne'⟩
    let K := xHFunctionFieldBar r.N ⊤
    let G := K ≃ₐ[Qb] K
    genusFF Qb K = r.g ∧ Nat.card {a : G // IsFourierModular r.N ⊤ ι a} = r.modular ∧
      ((∃ a : G, ¬ IsFourierModular r.N ⊤ ι a) → 2 * r.modular ≤ Nat.card G) := by
  have : NeZero r.N := ⟨r.pos.ne'⟩
  obtain ⟨hg, hm⟩ := section8a_holds r hr
  have h2 := (section8a_genus_ge_two r hr).trans hg.ge
  dsimp only
  rw [Specialization.genusFF_eq_analyticGenus, card_fourier_modular r.N ⊤ ι h2,
    exists_fourier_nonmodular_iff r.N ⊤ ι h2, card_fourierAut_eq_analytic r.N ⊤ h2]
  exact ⟨hg, hm, fun ⟨u, hu⟩ => section8a_two_mul_le_of_nonmodular r hr u hu⟩

#print axioms X0_48_fourier_full_aut
#print axioms X0_72_fourier_full_aut
#print axioms X0_64_fourier_full_aut
#print axioms X0_144_fourier_full_aut
#print axioms X0_128_fourier_candidates
#print axioms section8a_fourier
end Paper60.X0Aut
