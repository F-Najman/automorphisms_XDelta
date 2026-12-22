import MFFunction

/-! The descent conclusions of Corollaries 1.2 and 10.4 with actual scheme morphisms. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.OggPort Paper60.MarkedCurve
open Paper60.Specialization ClaudeWork.CorollaryX1 ClaudeWork.Corollary105 NormalizerLean
open scoped MatrixGroups

local notation "Qbar" => AlgebraicClosure ℚ

variable (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N]
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} {Δ : Subgroup (ZMod N)ˣ}

/-- Corollary 1.2 with descent along the compact forgetful morphism. -/
theorem corollary12 (R : RationalCurve N (pmOne N) κ) (S : RationalCurve N ⊤ κ)
    (hn : N = 13 ∨ 16 ≤ N) :
    Nat.card (CurveAut R) = 2 ^ N.primeFactors.card * (N.totient / 2) ∧
    (diamonds R).Normal ∧
    Nonempty (X1AtkinLehnerSystem N) ∧
    (∀ w : X1AtkinLehnerSystem N,
      Subgroup.closure ((diamonds R : Set (CurveAut R)) ∪
        Set.range (fun x => (pushMulEquiv R).symm (fourierAtkinLehner N ι hn w x))) = ⊤) ∧
    ∀ u : CurveAut R, IsModular ι R u ∧
      ∃! v : CurveAut S, IsModular ι S v ∧ LiesOver le_top R S u v := by
  obtain ⟨hc, hn, hw, hgen, hd⟩ := MarkedCurve.corollary12 ι R S hn
  refine ⟨hc, hn, hw, hgen, fun u => ?_⟩
  obtain ⟨hm, hv⟩ := hd u
  refine ⟨hm, ?_⟩
  simpa only [liesOver_iff] using hv

/-- Corollary 10.4 with descent along the compact forgetful morphism. -/
theorem corollary104 (R : RationalCurve N Δ κ) (S : RationalCurve N ⊤ κ)
    (hs : -1 ∈ Δ) (hg : 2 ≤ genusFF Qbar (xHFunctionFieldBar N Δ))
    (hex : ¬ IsExceptionalLevel N Δ) (hd : hDelta N Δ = hPart N) :
    NormG (GammaDeltaR N Δ) ≤ Norm0 N ∧
    Nat.card (CurveAut R) = Δ.index * sDelta N Δ ∧
    (¬ 4 ∣ N → ¬ 9 ∣ N → sDelta N Δ = sIota N Δ) ∧
    ∀ u : CurveAut R, ∃! v : CurveAut S, IsModular ι S v ∧ LiesOver le_top R S u v := by
  obtain ⟨hn, hc, hi, hdesc⟩ := MarkedCurve.corollary104 ι R S hs hg hex hd
  exact ⟨hn,hc,hi,fun u => by simpa only [liesOver_iff] using hdesc u⟩

#print axioms corollary12
#print axioms corollary104

end Paper60.Forget
