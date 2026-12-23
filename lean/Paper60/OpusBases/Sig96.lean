import Paper60.OpusFour.Gap128
import Paper60.X0Aut.Level96

/-! # Riemann–Hurwitz filters for the full group of `X₀(96)`

`X₀(96)` has genus 9 (`2g − 2 = 16`) and `#Aut ∈ {64, 128, 192, 320, 384}`
(`X0Aut.L96.card_aut_mem`). For the four orders above the modular count, `6 · 16 < n`, so the
quotient by the full group has genus zero and exactly three branch points
(`NearHurwitzWork.branch_mem`). The finite checks below list the possible ramification indices:

| order | indices |
|---:|---|
| 128 | 2, 4, 8 |
| 192 | 2, 3, 4, 6, 12 (signatures (2,3,12), (2,4,6), (3,3,4)) |
| 320 | 2, 4, 5 |
| 384 | 2, 3, 8 |

`ramificationIdx_mem`: under the corresponding order, every ramification index `> 1` of
`X₀(96) → X₀(96)/Aut` lies in the list. With `PlaceStab.dvd_ramificationIdx_of_fixed`, the order
of an automorphism with a fixed point divides one of these indices. This is queue item N9614. -/

namespace Paper60.OpusBases.Sig96

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.NearHurwitzWork Paper60.OpusFour.X128

def D128 : List ℕ := [2, 4, 8, 16, 32, 64, 128]
def D192 : List ℕ := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 192]
def D320 : List ℕ := [2, 4, 5, 8, 10, 16, 20, 32, 40, 64, 80, 160, 320]

theorem mem_D128 : ∀ x, 2 ≤ x → x ∣ 128 → x ∈ D128 :=
  mem_of_bounded (by norm_num) (by decide +kernel)
theorem mem_D192 : ∀ x, 2 ≤ x → x ∣ 192 → x ∈ D192 :=
  mem_of_bounded (by norm_num) (by decide +kernel)
theorem mem_D320 : ∀ x, 2 ≤ x → x ∣ 320 → x ∈ D320 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_128_16 : ∀ a ∈ D128, ∀ b ∈ D128, ∀ c ∈ D128,
    128 / a + 128 / b + 128 / c + 16 = 128 →
      a ∈ [2, 4, 8] ∧ b ∈ [2, 4, 8] ∧ c ∈ [2, 4, 8] := by
  decide +kernel

theorem triple_192_16 : ∀ a ∈ D192, ∀ b ∈ D192, ∀ c ∈ D192,
    192 / a + 192 / b + 192 / c + 16 = 192 →
      a ∈ [2, 3, 4, 6, 12] ∧ b ∈ [2, 3, 4, 6, 12] ∧ c ∈ [2, 3, 4, 6, 12] := by
  decide +kernel

theorem triple_320_16 : ∀ a ∈ D320, ∀ b ∈ D320, ∀ c ∈ D320,
    320 / a + 320 / b + 320 / c + 16 = 320 →
      a ∈ [2, 4, 5] ∧ b ∈ [2, 4, 5] ∧ c ∈ [2, 4, 5] := by
  decide +kernel

noncomputable instance finiteFieldAut : Finite (X0Batch.K0 96 ≃ₐ[ℂ] X0Batch.K0 96) :=
  X0Batch.finite_fieldAut Row96Hecke.base_genus (by norm_num)

theorem two_genus_sub_two : 2 * (genus ℂ (X0Batch.K0 96) : ℚ) - 2 = 16 := by
  rw [X0Batch.k_genus Row96Hecke.base_genus]
  norm_num

/-- The ramification index of a place under the full automorphism group. -/
noncomputable abbrev eFull (P : Place ℂ (X0Batch.K0 96)) : ℕ :=
  Place.ramificationIdx (IntermediateField.fixedField
    (⊤ : Subgroup (X0Batch.K0 96 ≃ₐ[ℂ] X0Batch.K0 96))) P

/-- **The ramification filters at the four larger orders.** -/
theorem ramificationIdx_mem (P : Place ℂ (X0Batch.K0 96)) (hP : 1 < eFull P) :
    (Nat.card (Analytic.Aut (gammaDelta 96 ⊤)) = 128 → eFull P ∈ [2, 4, 8]) ∧
    (Nat.card (Analytic.Aut (gammaDelta 96 ⊤)) = 192 → eFull P ∈ [2, 3, 4, 6, 12]) ∧
    (Nat.card (Analytic.Aut (gammaDelta 96 ⊤)) = 320 → eFull P ∈ [2, 4, 5]) ∧
    (Nat.card (Analytic.Aut (gammaDelta 96 ⊤)) = 384 → eFull P ∈ [2, 3, 8]) := by
  rw [X0Batch.card_aut_eq_card_fieldAut]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X0Batch.X0 96) [2, 4, 8] D128 mem_D128
      triple_128_16 (by norm_num) (by norm_num) (by norm_num) h two_genus_sub_two
    exact heS _ (hmem P hP)
  · obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X0Batch.X0 96) [2, 3, 4, 6, 12] D192 mem_D192
      triple_192_16 (by norm_num) (by norm_num) (by norm_num) h two_genus_sub_two
    exact heS _ (hmem P hP)
  · obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X0Batch.X0 96) [2, 4, 5] D320 mem_D320
      triple_320_16 (by norm_num) (by norm_num) (by norm_num) h two_genus_sub_two
    exact heS _ (hmem P hP)
  · obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X0Batch.X0 96) [2, 3, 8] D384 mem_D384
      triple_384_16 (by norm_num) (by norm_num) (by norm_num) h two_genus_sub_two
    exact heS _ (hmem P hP)

end Paper60.OpusBases.Sig96

#print axioms Paper60.OpusBases.Sig96.ramificationIdx_mem
