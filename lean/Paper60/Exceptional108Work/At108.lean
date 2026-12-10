import Paper60.Exceptional108Work.Count
import Paper60.Exceptional108Work.Interface
import Paper60.Exceptional108Work.NonModular108

/-! # `X₀(108)`: acceptance file (status: **proved**)

`exists_nonmodular_gamma0_108 : ∃ u : Analytic.Aut (gammaDelta 108 ⊤), ¬ Analytic.IsModular u`,
Harrison's Theorem 4.4, on the actual compact analytic curve `X₀(108)`.

Route (all on the actual curve, no model hypothesis):
* `Eta108`, `EtaJets108`: ten eta quotients are cusp forms of weight 2 on `Γ₀(108)`, with exactly
  certified `q`-expansions through `q⁷²`;
* `Coords108`: Harrison's `e₁, e₂, e₄, e₃, e₅, …, e₁₀` (printed `e₃, e₄` swapped) are explicit
  rational combinations; the 28 quadrics vanish on them (weight-4 Sturm bound `73`);
* `Cusps108`: ratios over `η(6τ)²η(18τ)²` descend to the curve with at most simple poles,
  all at cusps; exact pole orders of eta ratios at every cusp;
* `HilbertBound`: the quadric ideal has Hilbert function `≤ 18(n+1)`;
* `Sigma108`: `σ` is an involution of `GL₁₀(ℂ)` preserving the quadric ideal;
* `Field108`: the ratios generate the function field, their evaluation image has rank
  `≥ 17(n-1)`, so `σ` preserves all homogeneous relations;
* `NonModular108`: the induced biholomorphism sends the cusp `∞` to a non-cusp.

`Interface.exists_nonmodular_gamma0_108_of_model` (the earlier conditional route) is kept but not
used. -/

namespace Paper60

/-- **Harrison, Theorem 4.4.**  The actual modular curve `X₀(108)` has an automorphism that is
not modular (not induced by the normalizer of `Γ₀(108)`). -/
theorem exists_nonmodular_gamma0_108 :
    ∃ u : Analytic.Aut (gammaDelta 108 ⊤), ¬ Analytic.IsModular u :=
  Exceptional108.exists_nonmodular

#print axioms exists_nonmodular_gamma0_108
#print axioms gammaDelta108_genus
#print axioms gamma0_108_modularAut_count
#print axioms exists_nonmodular_gamma0_108_of_model
#print axioms Exceptional108.sigma_mem_variety
#print axioms Exceptional108.sigma_sigma
#print axioms Exceptional108.sigma_infty_not_in_orbit

end Paper60
