import Paper60.ExceptionalPositiveWork.Five
import RMScanTotal

/-! # RMScanExceptional: levels 37, 63 and 108 (r2)

main.tex l. 575: "As a check of the method, the curves of levels $37$, $63$ and $108$ left by the scan
are exactly the curves of these levels in \Cref{main_theorem}."

Here, for the abstract condition `Prop41` (any good prime, no bound on `ℓ`), we prove the stronger
exact statement at these three levels: an eligible `Δ` satisfies a condition of Proposition 4.1 iff it
is not one of the five exceptional curves of Theorem 1.1, iff it is not printed. The negative direction
uses the library's non-modular automorphisms of the five curves
(`Paper60.exists_nonmodular_of_isExceptionalLevel`) and the criterion
(`OggPort.modularityCriterion_analytic`). This is the only negative statement about `Prop41` made in
the r2 modules; for the other 82 printed curves no such claim is made.
-/

set_option autoImplicit false

namespace Paper60.RMScan
open Paper60.IndependentWork.GenusEnumeration Paper60.OggPort Paper60.OggPort.Scan

/-- `Prop41` (with genus `≥ 2`) forces all analytic automorphisms to be modular. -/
theorem prop41_analytic_modular {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (h : Prop41 N Δ) :
    ∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u := by
  obtain ⟨ℓ, hp, hℓ, h⟩ := h
  exact modularityCriterion_analytic Δ ℓ hℓ hs hg h

/-- **The five exceptional curves satisfy none of the conditions of Proposition 4.1, at any good
prime.** -/
theorem not_prop41_of_exceptional {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (he : IsExceptionalLevel N Δ) : ¬ Prop41 N Δ := by
  intro h
  obtain ⟨u, hu⟩ := exists_nonmodular_of_isExceptionalLevel N Δ he
  exact hu (prop41_analytic_modular Δ hs hg h u)

/-- **Levels 37, 63, 108.** For every signed `Δ` of genus `≥ 2` at one of these levels, the
following are equivalent: `Δ` satisfies a condition of Proposition 4.1; `Δ` is not exceptional
(Theorem 1.1); `Δ` is not among the 87 printed curves. -/
theorem levels_37_63_108 {N : ℕ} [NeZero N] (hN : N = 37 ∨ N = 63 ∨ N = 108)
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) :
    (Prop41 N Δ ↔ ¬ IsExceptionalLevel N Δ) ∧
    (¬ IsExceptionalLevel N Δ ↔
      ¬ ∃ m, ∃ hv : validB N m = true, (N, m) ∈ printed ∧ maskSub m hv = Δ) := by
  have hpr : ¬ IsExceptionalLevel N Δ ↔
      ¬ ∃ m, ∃ hv : validB N m = true, (N, m) ∈ printed ∧ maskSub m hv = Δ := by
    constructor
    · rintro hne ⟨m, hv, hm, rfl⟩
      exact hne ((printed_exceptional_iff hm hv).mpr hN)
    · intro hnp he
      exact hnp (exceptional_printed Δ hs he)
  refine ⟨⟨fun h he => not_prop41_of_exceptional Δ hs hg he h, fun hne => ?_⟩, hpr⟩
  exact prop41_outside_printed (by omega) (by omega) Δ hs hg (hpr.mp hne)

#print axioms prop41_analytic_modular
#print axioms not_prop41_of_exceptional
#print axioms levels_37_63_108

end Paper60.RMScan
