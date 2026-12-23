import Paper60.SectionEight.Central48Covers
import Paper60.NextCountsWork.Level24
import Paper60.NextCountsWork.Level24B

/-! # The unramified double covers of the two quartics at level 24

Each smooth plane quartic has genus three. The two generation theorems
identify its function field with the full meromorphic function field of
the corresponding intermediate curve.
-/

namespace Paper60.SectionEight.Central48Covers

open TauCeti TauCeti.RiemannSurface
open Paper60.ClaudeWork.DescentModular

private theorem genus_field (D : Subgroup (ZMod 24)ˣ) :
    TauCeti.genus ℂ (MeromorphicFunction (Analytic.Curve (L24Genus.H D))) =
      Analytic.genus (gammaDelta 24 D) :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    (analyticGenus_eq_genus (X := Analytic.Curve (L24Genus.H D)))

/-- Table 1, row 2, with diamond subgroup {±1, ±5}. -/
theorem genus_delta24 : Analytic.genus (gammaDelta 24 L24B.D24) = 3 := by
  rw [← genus_field]
  exact genus_eq_of_isHomogeneous (K := ℂ) L24B.G2P_isHomogeneous L24B.G2P_smooth
    L24B.model24.1 L24B.hgen24 L24B.model24.2.1

/-- Table 1, row 1, with diamond subgroup {±1, ±7}. -/
theorem genus_seven : Analytic.genus (gammaDelta 24 L24.D24) = 3 := by
  rw [← genus_field]
  exact genus_eq_of_isHomogeneous (K := ℂ) L24.GP_isHomogeneous L24.GP_smooth
    L24.model24.1 L24.hgen24 L24.model24.2.1

theorem cover_24 :
    degree (forget pmOne_le_delta24) = 2 ∧ IsCoveringMap (forget pmOne_le_delta24) :=
  cover_24_of_genus genus_delta24

theorem cover_seven :
    degree (forget pmOne_le_seven) = 2 ∧ IsCoveringMap (forget pmOne_le_seven) :=
  cover_seven_of_genus genus_seven

end Paper60.SectionEight.Central48Covers
