import MF82Descent
import CorollariesAfterTraces

/-! # Remark 9.2 (`rem:lift`) on the marked rational curves

Manuscript `main.tex` (fd7834f), lines 668–670:
"If an automorphism ū of X₀(N) lifts to an automorphism u of X_Δ(N), then u is modular if and only
if ū is modular by Lemma 5.2. Hence, by Theorem 1.1, the non-modular automorphisms of X₀(63) lift
to no curve X_Δ(63) other than X₀(63) and X_{Δ63}(63), and those of X₀(108) lift to no curve
X_Δ(108) with Δ ≠ (ℤ/108ℤ)ˣ."

"Lifts" is `Paper60.Forget.LiesOver le_top R S u v`: `u` and `v` commute with the forgetful
morphism `X_Δ(N) → X₀(N)` of the marked rational models over `Q̄`. The first sentence is the marked
Lemma 5.2, `Paper60.Forget.lemma52` (any genera). The second is transported here from the Fourier
version `Paper60.OggPort.remark92_fourier` via `Paper60.Forget.liesOver_iff`.
-/

set_option autoImplicit false

namespace Paper60.RMMisc

open ModularCurve Paper60.Arithmetic Paper60.SectionThree Paper60.OggPort Paper60.MarkedCurve
open Paper60.Forget

local notation "Qbar" => AlgebraicClosure ℚ

/-- **Remark 9.2, first sentence**, on the marked curves (a restatement of `Forget.lemma52`). -/
theorem remark92_lift_iff {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ)
    (R : RationalCurve N Δ κ) (S : RationalCurve N ⊤ κ) {u : CurveAut R} {v : CurveAut S}
    (hv : LiesOver le_top R S u v) : IsModular ι R u ↔ IsModular ι S v :=
  lemma52 le_top R S hs ι hv

/-- **Remark 9.2, second sentence**, on the marked curves: at `N = 63, 108`, if a non-modular
automorphism of `X₀(N)` lifts to `X_Δ(N)`, then `Δ = (ℤ/Nℤ)ˣ` or `N = 63` and `Δ = Δ₆₃`. -/
theorem remark92_marked (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : N = 63 ∨ N = 108)
    (R : RationalCurve N Δ κ) (S : RationalCurve N ⊤ κ) (u : CurveAut R) (v : CurveAut S)
    (hv : LiesOver le_top R S u v) (hnm : ¬ IsModular ι S v) :
    Δ = ⊤ ∨ (N = 63 ∧ HEq Δ delta63) :=
  remark92_fourier ι Δ hs hn (pull S v) hnm (pull R u) ((liesOver_iff le_top R S u v).mp hv)

end Paper60.RMMisc

#print axioms Paper60.RMMisc.remark92_lift_iff
#print axioms Paper60.RMMisc.remark92_marked
