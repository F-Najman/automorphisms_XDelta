import Paper60.CMScanWork.ExactClass

/-! # WholeClass: the checker's `classBound` bounds every imaginary quadratic class number

For an imaginary quadratic field `K` of discriminant `-D` with `D > 0`:

* `-D` is a fundamental discriminant (`Multiquadratic.isFundamentalDiscr_discr`), hence
  `-D ≡ 0, 1 (mod 4)`. This rules out `D = 1` and `D = 2`, so `3 ≤ D`.
* For `D ≤ 10^7`, `classBound D = #(bucket (10^7) D) = h(K)` by `ExactClass.result`.
* For `D > 10^7`, `classBound D` is the analytic bound and
  `SectionSixClassNumbers.integerTail` gives `h(K) ≤ classBound D`. -/

namespace Paper60.CMScanWork.WholeClass

open TauCeti Paper60.CMScanSpec

universe v

/-- A positive `D` with `-D` fundamental is at least `3`. -/
theorem three_le_of_fundamental (D : ℕ) (hD : 0 < D)
    (hf : Int.IsFundamentalDiscr (-(D : ℤ))) : 3 ≤ D := by
  have h := hf.emod_four_eq_zero_or_one
  by_contra hlt
  interval_cases D <;> simp_all

/-- The discriminant of an imaginary quadratic field is `-D` with `3 ≤ D`. -/
theorem three_le_of_discr (K : Type v) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (D : ℕ) (hD : 0 < D)
    (hdisc : NumberField.discr K = -(D : ℤ)) : 3 ≤ D :=
  three_le_of_fundamental D hD (hdisc ▸ Multiquadratic.isFundamentalDiscr_discr hK)

theorem result : Goal.WholeClass.{v} := by
  intro K _ _ _ hK D hD hdisc
  have h3 := three_le_of_discr K hK D hD hdisc
  by_cases hsmall : D ≤ 10 ^ 7
  · have hEq : classBound D = NumberField.classNumber K := by
      simp only [classBound, hsmall, ↓reduceIte]
      exact ExactClass.result.{v} K hK (10 ^ 7) D h3 hsmall hdisc
    exact ⟨hEq.ge, fun _ => hEq⟩
  · have hlt : 10 ^ 7 < D := Nat.lt_of_not_le hsmall
    refine ⟨?_, fun h => absurd h hsmall⟩
    simp only [classBound, hsmall, ↓reduceIte]
    exact SectionSixClassNumbers.integerTail.{v} K hK D hlt hdisc

end Paper60.CMScanWork.WholeClass
