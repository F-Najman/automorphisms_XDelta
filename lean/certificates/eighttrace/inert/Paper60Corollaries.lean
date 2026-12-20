import CorollaryOrderInputs

/-! # The five corollaries of Paper 60

Numbering as in the December 20 manuscript. The group is the automorphism
group of the arithmetic Fourier field over the algebraic closure of ℚ.
For 3.4 the CM bound is stated on the cusp space.
-/

set_option autoImplicit false

namespace Paper60.OggPort.Corollaries
open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionSeven
open ClaudeWork.CorollaryX1 ClaudeWork.Corollary105 NormalizerLean
open scoped MatrixGroups

noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[Qb] Fa n d)

theorem genus_x1_fourier_iff (N : ℕ) [NeZero N] :
    2 ≤ genusFF Qb (Fa N (pmOne N)) ↔ N = 13 ∨ 16 ≤ N := by
  rw [genusFF_eq_analyticGenus, genus_x1_iff]

theorem corollary12 (N : ℕ) [NeZero N] (ι : Qb →ₐ[ℚ] ℂ)
    (hn : N = 13 ∨ 16 ≤ N) : FourierX1Conclusion N ι hn :=
  corollary12_fourier_complete N ι hn

variable (ι : Qb →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

theorem corollary13 (hsq : Squarefree N) (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qb (Fa N Δ)) :
    (∃ a : Ga N Δ, ¬ IsFourierModular N Δ ι a) ↔
      N = 37 ∧ (HEq Δ (⊤ : Subgroup (ZMod 37)ˣ) ∨ HEq Δ delta37) :=
  corollary13_fourier classification.1 ι Δ hsq hs hg

theorem corollary34 (κ : CyclotomicField N ℚ →ₐ[ℚ] Qb)
    (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < genusFF Qb (Fa N Δ) - 1)
    (a : Ga N Δ) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
    ∀ d : (ZMod N)ˣ,
      (∃ σ, levelCyclotomicCharacter N κ σ = d ^ 2) ∧
      ∀ σ, levelCyclotomicCharacter N κ σ = d ^ 2 →
        cyclotomicDiamondConj N Δ κ σ a =
          arithmeticDiamond N Δ d * a * (arithmeticDiamond N Δ d)⁻¹ :=
  corollary34_fourier Δ κ hcm a

theorem corollary104 (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qb (Fa N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (hd : hDelta N Δ = hPart N) :
    NormG (GammaDeltaR N Δ) ≤ Norm0 N ∧
    Nat.card (Ga N Δ) = Δ.index * sDelta N Δ ∧
    (¬ 4 ∣ N → ¬ 9 ∣ N → sDelta N Δ = sIota N Δ) ∧
    ∀ a : Ga N Δ, ∃! b : Ga N ⊤, IsFourierModular N ⊤ ι b ∧
      ∀ f : Fa N ⊤, a (fourierForget N le_top f) = fourierForget N le_top (b f) :=
  corollary104_fourier classification.1 ι Δ hs hg hex hd

theorem corollary106 (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qb (Fa N Δ)) (hex : ¬ IsExceptionalLevel N Δ) :
    (Nat.card (Ga N Δ) : ℚ) =
      Δ.index * (psi N / psi (nStar N Δ)) * wStar N Δ :=
  corollary106_fourier classification.1 Δ hs hg hex

#print axioms genus_x1_fourier_iff
#print axioms corollary12
#print axioms corollary13
#print axioms corollary34
#print axioms corollary104
#print axioms corollary106

end
end Paper60.OggPort.Corollaries
