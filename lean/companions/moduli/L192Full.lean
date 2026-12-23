import L192Base
import L82Level192Full
import L82Modular

/-! Modularity at level 192 via the degree-two map to X₀(192). -/
set_option autoImplicit false
namespace Paper60.Lemma82
open Paper60.Arithmetic Paper60.Forget ModularCurve AlgebraicCurve Paper60.NearHurwitzWork.L192
local notation "Qb" => AlgebraicClosure ℚ

theorem baseModular192 {κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb}
    (S : RationalCurve 192 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    ∀ v : SectionThree.CurveAut S, MarkedCurve.IsModular ι S v :=
  Modular.marked_of_analytic S ι
    ((by decide : 2 ≤ 21).trans X0Aut.X0_192_full_aut.1.ge)
    X0Aut.X0_192_full_aut.2.2

theorem modular_192 (κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 192 D192 κ) (ι : Qb →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 192 (⊤ : Subgroup (ZMod 192)ˣ) κ
  exact (Level192Full.row192 κ R S ι).2.2 (baseModular192 S ι)

theorem Summary.row192_full {κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 192 (NormalizerLean.Table1.entries 41).subgroup κ)
    (S : RationalCurve 192 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  ⟨Level192Full.row192 κ R S ι, modular_192 κ R ι⟩

#print axioms baseModular192
#print axioms modular_192
#print axioms Summary.row192_full
end Paper60.Lemma82
