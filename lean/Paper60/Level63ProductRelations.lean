import Paper60.Level63QuadricRank
import Paper60.Level63CanonicalForms

/-! The 21 supplied quadrics form the full space of homogeneous quadratic relations
on the actual modular-form coordinates. -/
namespace Paper60.Level63.QuadricRank
open CanonicalQExpansion CanonicalGenerators UpperHalfPlane
open scoped BigOperators ModularForm UpperHalfPlane Matrix

noncomputable section

def productForm (a : Fin 45) : ModularForm Group63 4 :=
  (coordinateForm (monomial a).1).mul (coordinateForm (monomial a).2)

def evaluate (c : Fin 45 → ℂ) : ModularForm Group63 4 := ∑ a, c a • productForm a

private def sortedIndex : Fin 9 → Fin 9 → Fin 45 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8],
  ![1, 9, 10, 11, 12, 13, 14, 15, 16],
  ![2, 10, 17, 18, 19, 20, 21, 22, 23],
  ![3, 11, 18, 24, 25, 26, 27, 28, 29],
  ![4, 12, 19, 25, 30, 31, 32, 33, 34],
  ![5, 13, 20, 26, 31, 35, 36, 37, 38],
  ![6, 14, 21, 27, 32, 36, 39, 40, 41],
  ![7, 15, 22, 28, 33, 37, 40, 42, 43],
  ![8, 16, 23, 29, 34, 38, 41, 43, 44]]

private theorem sorted_cases : ∀ i j, monomial (sortedIndex i j) = (i,j) ∨
    monomial (sortedIndex i j) = (j,i) := by decide

private theorem product_sorted (i j : Fin 9) :
    productForm (sortedIndex i j) = (coordinateForm i).mul (coordinateForm j) := by
  rcases sorted_cases i j with e | e
  · simp [productForm, e]
  · ext τ
    simp only [productForm, e]
    exact mul_comm (coordinateForm j τ) (coordinateForm i τ)

private theorem collect_equation : ∀ q a,
    equation q a = ∑ i : Fin 9, ∑ j : Fin 9,
      if a = sortedIndex i j then quadrics q i j else 0 := by decide +kernel

theorem evaluate_equation (q : Fin 21) : evaluate (fun m => (equation q m : ℂ)) = 0 := by
  rw [← coordinate_relations q]
  unfold evaluate relation
  simp only [collect_equation, Int.cast_sum, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_smul, product_sorted]

private def Q := TauCeti.ModularForm.qExpansionLinearMap
  (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63))
  Group63.strictWidthInfty_mem_strictPeriods (4 : ℤ)

private theorem sample_product (a : Fin 45) (t : Fin 24) :
    PowerSeries.coeff (sample t).val (Q (productForm a)) = (fourier a t : ℂ) := by
  rw [fourier_spec]
  let i := (monomial a).1
  let j := (monomial a).2
  let n := sample t
  change PowerSeries.coeff n.val (qExpansion Group63.strictWidthInfty
    ((coordinateForm i).mul (coordinateForm j))) = _
  rw [ModularForm.qExpansion_mul
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63))
    Group63.strictWidthInfty_mem_strictPeriods, PowerSeries.coeff_mul, prodJet]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h₁ : p.1 < 65 := by omega
  have h₂ : p.2 < 65 := by omega
  have e₁ : Fin.ofNat 65 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
  have e₂ : Fin.ofNat 65 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
  rw [e₁, e₂, ← coordinate_coeff i, ← coordinate_coeff j]
  rfl

/-- Every homogeneous quadratic relation among the nine actual cusp forms has a
unique set of coefficients in the archived list. -/
theorem evaluate_zero_iff (c : Fin 45 → ℂ) :
    evaluate c = 0 ↔ ∃! b : Fin 21 → ℂ,
      c = ∑ q, b q • (fun m => (equation q m : ℂ)) := by
  constructor
  · intro h
    have hc (t : Fin 24) : ∑ a, c a * fourier a t = 0 := by
      have hh := congrArg (fun f => PowerSeries.coeff (sample t).val (Q f)) h
      simpa [evaluate, map_sum, map_smul, sample_product] using hh
    refine ⟨(fun q => c (pivot q) / 6), ?_, ?_⟩
    · ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
        ← Finset.sum_div, decompose c hc]
      ring
    · intro b hb
      funext q
      have hq := congrFun hb (pivot q)
      simp [Finset.sum_apply, equation_pivot, apply_ite] at hq
      linear_combination - (1/6 : ℂ) * hq
  · rintro ⟨b, hb, _⟩
    rw [hb]
    unfold evaluate
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    change ∑ q, b q • evaluate (fun m => (equation q m : ℂ)) = 0
    simp [evaluate_equation]

end
end Paper60.Level63.QuadricRank
