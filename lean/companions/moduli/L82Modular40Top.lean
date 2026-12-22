import L82Level40Full
import L82Modular

/-! # Every automorphism of X_Δ(40), Δ = ⟨−1, 39, 21⟩, is modular, via the paper's Δ' = (ℤ/40)ˣ

Unconditional: `lemma82_40_top` (Lemma 8.2(a) over X₀(40), through the deck norm) and the analytic
`OpusBases.Level40.X0_40_all_modular` for X₀(40), transferred by Worker 1's
`Modular.marked_of_analytic` (`OggPort.fourier_all_modular_iff`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open ModularCurve AlgebraicCurve Paper60.OggPort Paper60.Arithmetic Paper60.Forget

local notation "Qbar" => AlgebraicClosure ℚ

/-- **All automorphisms of X_Δ(40), Δ = ⟨−1, 39, 21⟩, are modular** (via Δ' = (ℤ/40)ˣ). -/
theorem modular_40_top (κ : CyclotomicField 40 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 40 Paper60.NearHurwitzWork.L40a.D40a κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 40 (⊤ : Subgroup (ZMod 40)ˣ) κ
  exact Modular.modular_of_descent (lemma82_40_top κ R S ι)
    (Modular.marked_of_analytic S ι (by rw [genus_X0_40]; decide)
      Paper60.OpusBases.Level40.X0_40_all_modular)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.modular_40_top
