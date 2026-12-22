import L82T11at48

/-! # Lemma 8.2(a) at level 48 in the paper's form — UNCONDITIONAL (Worker 1)

Table 1, zero-based row 23: `Δ = Da = ⟨−1, 25, 47⟩`, `Δ' = (ℤ/48)ˣ` (deck group `ℤ/2 × ℤ/2`,
generated modulo `Da` by `⟨13⟩` and `⟨5⟩`), downstairs `X₀(48)` (genus 3).
* `⟨13⟩`: Frobenius at 13 (`Level48.powerSeparates_d13`, existing Hecke data `Row48Hecke.T13X_*`).
* `⟨5⟩`: twisted Frobenius at 11 and the three-involution separation `Sep48.commute_of_three_involutions`;
  the T₁₁ cusp-form identities are certified in `L82T11at48.cuspTests48at11`.
* Modularity of `X₀(48)`: `X0Aut.X0_48_fourier_full_aut` (X₀(48)-specific, Hurwitz argument). -/

set_option autoImplicit false

namespace Paper60.Lemma82.Level48Full

open ModularCurve Paper60.Arithmetic Paper60.Forget Paper60.Row48Hecke Level48Paper

local notation "Qbar" => AlgebraicClosure ℚ

/-- `⟨5⟩` is power-separated on `V₂(J_Da(48))` by a Frobenius at 11. -/
theorem powerSeparates_48_d5 : PowerSeparates 48 Da Level48Paper.d5 :=
  powerSeparates_48_d5_of_cusp_tests T11at48.cuspTests48at11

/-- **Lemma 8.2(a) at level 48, paper form**: `Δ = ⟨−1,25,47⟩ ⊂ Δ' = (ℤ/48)ˣ`. -/
theorem lemma82_48 {κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar} (R : RationalCurve 48 Da κ)
    (S : RationalCurve 48 ⊤ κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : Da ≤ ⊤) R S ι :=
  lemma82_48_paper_of_cusp_tests T11at48.cuspTests48at11 R S ι

/-- **All automorphisms of `X_Δ(48)`, `Δ = ⟨−1,25,47⟩`, are modular**, through Lemma 8.2(a) over
`X₀(48)` (downstairs: `X0Aut.X0_48_fourier_full_aut`). -/
theorem modular_48_paper (κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar) (R : RationalCurve 48 Da κ)
    (ι : Qbar →ₐ[ℚ] ℂ) : ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  modular_48_paper_of_cusp_tests T11at48.cuspTests48at11 κ R ι

end Paper60.Lemma82.Level48Full

#print axioms Paper60.Lemma82.Level48Full.powerSeparates_48_d5
#print axioms Paper60.Lemma82.Level48Full.lemma82_48
#print axioms Paper60.Lemma82.Level48Full.modular_48_paper
