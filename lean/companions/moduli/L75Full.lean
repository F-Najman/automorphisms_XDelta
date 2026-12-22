import L75Hecke
import L82Apply75
import L82Modular
import Paper60.OpusBases.T2Row2

/-! The level-75 application of Lemma 8.2(a) on the marked curves.
The base classification used here is the independent order-six argument
for Table 2, row 2. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper60.Lemma82
open Paper60.Arithmetic Paper60.Forget ModularCurve AlgebraicCurve Paper60.NearHurwitzWork.L75

local notation "Qb" => AlgebraicClosure ℚ
local notation "Dp" => Paper60.OpusFour.Table2Row2.Da

theorem cuspTests75 : CuspTests75 := Chart75.tests

theorem powerSeparates75 : PowerSeparates 75 D75 d11_75 :=
  powerSeparates_75_of_cusp_tests cuspTests75

theorem crossVanishes75 (κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 75 D75 κ) : CrossVanishes R Dp :=
  crossVanishes_75_of_cusp_tests cuspTests75 κ R

theorem lemma82_75 (κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 75 D75 κ) (S : RationalCurve 75 Dp κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion D75_le_Dp R S ι :=
  lemma82_75_of_cusp_tests cuspTests75 κ R S ι

theorem baseModular75 {κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb}
    (S : RationalCurve 75 Dp κ) (ι : Qb →ₐ[ℚ] ℂ) :
    ∀ v : SectionThree.CurveAut S, MarkedCurve.IsModular ι S v :=
  Modular.marked_of_analytic S ι
    ((by decide : 2 ≤ 9).trans OpusBases.T2Row2.table2_row2_full.1.ge)
    OpusBases.T2Row2.table2_row2_full.2.2

theorem modular_75 (κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 75 D75 κ) (ι : Qb →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 75 Dp κ
  exact (lemma82_75 κ R S ι).2.2 (baseModular75 S ι)

theorem Summary.row75 {κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 75 (NormalizerLean.Table1.entries 36).subgroup κ)
    (S : RationalCurve 75 (NormalizerLean.Table2.entries 2).subgroup κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion D75_le_Dp R S ι ∧
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  ⟨lemma82_75 κ R S ι, modular_75 κ R ι⟩

#print axioms cuspTests75
#print axioms powerSeparates75
#print axioms crossVanishes75
#print axioms lemma82_75
#print axioms baseModular75
#print axioms modular_75
#print axioms Summary.row75

end Paper60.Lemma82
