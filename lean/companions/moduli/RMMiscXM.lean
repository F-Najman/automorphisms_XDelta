import MarkedTheorem11
import Paper60.FullLevel.Transport

/-! # Remark 10.7 (`rem:XM`): `#Aut(X(M)_Q̄) = #PSL₂(ℤ/Mℤ)` on the arithmetic models

Manuscript `main.tex` (fd7834f), line 799: "… In the latter case h'_Δ = M and n'_Δ = 1, and
Corollary 10.6 gives #Aut(X(M)_Q̄) = i_Δ ψ(M²) = #PSL₂(ℤ/Mℤ) for M ≥ 7, which was proved by Bars,
Kontogeorgis and Xarles [BKX13, Theorem 4]."

Here `X(M) = X_Δ(M²)` with `Δ = {d ≡ ±1 (mod M)}` (`FullLevel.squareDelta M`). The analytic
statements (`FullLevel.square_twice_card_aut`, `square_card_formula`, `square_all_modular`,
`nStar_eq_one`, `NormalizerLean.hStar_deltaPm_sq`) are transported to the arithmetic Fourier field
and to every marked rational curve. `#PSL₂(ℤ/Mℤ)` is written `#SL₂(ℤ/Mℤ)/2` (for `M ≥ 3`, `-1 ≠ 1`).
-/

set_option autoImplicit false

namespace Paper60.RMMisc

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.FullLevel NormalizerLean
open scoped MatrixGroups

local notation "Qbar" => AlgebraicClosure ℚ

variable (M : ℕ) [NeZero M]

/-- **Remark 10.7 on the arithmetic Fourier field of `X(M)`**, `M ≥ 7`: `h'_Δ = M`, `n'_Δ = 1`,
genus `≥ 2`, `2 #Aut = #SL₂(ℤ/Mℤ)`, `#Aut = i_Δ ψ(M²)`, and all automorphisms are modular. -/
theorem remark107_fourier (hM : 7 ≤ M) (ι : Qbar →ₐ[ℚ] ℂ) :
    let L := xHFunctionFieldBar (M ^ 2) (squareDelta M)
    hStar (M ^ 2) (squareDelta M) = M ∧ nStar (M ^ 2) (squareDelta M) = 1 ∧
    2 ≤ genusFF Qbar L ∧
    2 * Nat.card (L ≃ₐ[Qbar] L) = Nat.card SL(2, ZMod M) ∧
    (Nat.card (L ≃ₐ[Qbar] L) : ℚ) = (squareDelta M).index * psi (M ^ 2) ∧
    ∀ a : L ≃ₐ[Qbar] L, IsFourierModular (M ^ 2) (squareDelta M) ι a := by
  intro L
  have hg := square_genus_ge_two M hM
  have hc := card_fourierAut_eq_analytic (M ^ 2) (squareDelta M) hg
  refine ⟨hStar_deltaPm_sq M, nStar_eq_one M, ?_, ?_, ?_, ?_⟩
  · rw [Specialization.genusFF_eq_analyticGenus]; exact hg
  · rw [hc]; exact square_twice_card_aut M hM
  · rw [hc]; exact square_card_formula M hM
  · exact (fourier_all_modular_iff (M ^ 2) (squareDelta M) ι hg).mpr (square_all_modular M hM)

/-- **Remark 10.7 on the marked rational curves** `X(M) = X_Δ(M²)`, `M ≥ 7`. -/
theorem remark107_marked (hM : 7 ≤ M) (ι : Qbar →ₐ[ℚ] ℂ)
    (κ : CyclotomicField (M ^ 2) ℚ →ₐ[ℚ] Qbar)
    (R : Arithmetic.RationalCurve (M ^ 2) (squareDelta M) κ) :
    2 * Nat.card (SectionThree.CurveAut R) = Nat.card SL(2, ZMod M) ∧
    (Nat.card (SectionThree.CurveAut R) : ℚ) = (squareDelta M).index * psi (M ^ 2) ∧
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := remark107_fourier M hM ι
  refine ⟨?_, ?_, fun u => h3 _⟩
  · rw [MarkedCurve.card_aut R]; exact h1
  · rw [MarkedCurve.card_aut R]; exact h2

end Paper60.RMMisc

#print axioms Paper60.RMMisc.remark107_fourier
#print axioms Paper60.RMMisc.remark107_marked
