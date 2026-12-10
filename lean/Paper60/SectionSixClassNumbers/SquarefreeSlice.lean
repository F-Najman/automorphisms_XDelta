import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger

/-!
# Exact class numbers for the square-free levels 213, 285, 429 (Proposition 6.9)

A quadratic field of discriminant `-D` with `D ∣ 213`, `D ∣ 285` or `D ∣ 429` has
`D ∈ {3, 11, 15, 19, 39, 71, 95, 143}`: these are the divisors with `-D ≡ 0, 1 (mod 4)`
(Stickelberger). Its class number is the number of primitive reduced forms of discriminant
`-D` (Tau Ceti), which the kernel evaluates.
-/

namespace Paper60.SectionSixClassNumbers

universe u

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The divisors `n` of `213`, `285` or `429` with `n ≡ 0, 3 (mod 4)`. -/
theorem levels_of_dvd : ∀ n : ℕ, n < 430 → (n ∣ 213 ∨ n ∣ 285 ∨ n ∣ 429) →
    (n % 4 = 0 ∨ n % 4 = 3) →
    (n = 3 ∨ n = 11 ∨ n = 15 ∨ n = 19 ∨ n = 39 ∨ n = 71 ∨ n = 95 ∨ n = 143) := by
  decide +kernel

theorem squarefreeSlice :
    ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ D : ℕ, 0 < D → NumberField.discr K = -(D : ℤ) →
      (D ∣ 213 ∨ D ∣ 285 ∨ D ∣ 429) →
      (D, NumberField.classNumber K) ∈ ([(3, 1), (11, 1), (15, 2), (19, 1),
        (39, 4), (71, 7), (95, 8), (143, 10)] : List (ℕ × ℕ)) := by
  intro K _ _ hK D hD hdisc hdvd
  have h4 := TauCeti.NumberField.discr_emod_four_eq_zero_or_one K
  rw [hdisc] at h4
  rw [TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdisc]
  have hD' : D = 3 ∨ D = 11 ∨ D = 15 ∨ D = 19 ∨ D = 39 ∨ D = 71 ∨ D = 95 ∨ D = 143 := by
    have hm : D % 4 = 0 ∨ D % 4 = 3 := by omega
    have hle : D < 430 := by
      rcases hdvd with h | h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
    exact levels_of_dvd D hle hdvd hm
  rcases hD' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Paper60.SectionSixClassNumbers
