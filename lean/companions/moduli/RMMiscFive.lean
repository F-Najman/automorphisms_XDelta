import MarkedTheorem11
import CheckFiveArithmetic

/-! # The orders of the five exceptional curves on the marked rational curves

Manuscript `main.tex` (fd7834f), line 686: "The five curves of Theorem 1.1, in the order in which
they are listed there, have 4, 48, 216, 12 and 96 automorphisms, of which 2, 24, 108, 6 and 48 are
modular." (Together with the genera 2, 5, 10, 4, 9.) The Fourier-field version is
`Paper60.OggPort.five_counts`; here it is transported to every marked rational model
(`MarkedCurve.card_aut`, `MarkedCurve.card_modular`).
-/

set_option autoImplicit false

namespace Paper60.RMMisc

open AlgebraicCurve ModularCurve Paper60.OggPort

local notation "Qbar" => AlgebraicClosure ℚ

/-- Counts on a marked curve. -/
def MarkedCounts (ι : Qbar →ₐ[ℚ] ℂ) (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (genus total modular : ℕ) : Prop :=
  genusFF Qbar (xHFunctionFieldBar N Δ) = genus ∧
  ∀ (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) (R : Arithmetic.RationalCurve N Δ κ),
    Nat.card (SectionThree.CurveAut R) = total ∧
    Nat.card {u : SectionThree.CurveAut R // MarkedCurve.IsModular ι R u} = modular

theorem markedCounts_of_fourier (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {g t m e : ℕ} (h : FourierCounts ι N Δ g t m e) : MarkedCounts ι N Δ g t m :=
  ⟨h.1, fun _ R => ⟨(MarkedCurve.card_aut R).trans h.2.1,
    (MarkedCurve.card_modular ι R).trans h.2.2.1⟩⟩

/-- **The five exceptional curves on the marked rational curves**: `X₀(37)`, `X₀(63)`, `X₀(108)`,
`X_{Δ37}(37)`, `X_{Δ63}(63)` have genera `2, 5, 10, 4, 9`, and `4, 48, 216, 12, 96`
automorphisms, of which `2, 24, 108, 6, 48` are modular. -/
theorem five_marked (ι : Qbar →ₐ[ℚ] ℂ) :
    MarkedCounts ι 37 ⊤ 2 4 2 ∧ MarkedCounts ι 63 ⊤ 5 48 24 ∧ MarkedCounts ι 108 ⊤ 10 216 108 ∧
    MarkedCounts ι 37 delta37 4 12 6 ∧ MarkedCounts ι 63 delta63 9 96 48 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := five_counts ι
  exact ⟨markedCounts_of_fourier ι h1, markedCounts_of_fourier ι h3, markedCounts_of_fourier ι h5,
    markedCounts_of_fourier ι h2, markedCounts_of_fourier ι h4⟩

end Paper60.RMMisc

#print axioms Paper60.RMMisc.five_marked
