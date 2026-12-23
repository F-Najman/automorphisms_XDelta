import Paper60.OpusBases.X81.Sections
import Paper60.OpusBases.X81.Cubic
import Paper60.Level63CanonicalFieldGeneration
import Paper60.X0Batch.Genera

/-! # The cyclic trigonal model of X₀(81)

With the canonical coordinates `r = (u, x₁, x₂, Y)/e₂` of `X81.Sections`, put `t = r₁/r₀ = x₁/u`
and `y = r₃/r₀ = Y/u`. Then `r = r₀ · (1, t, t², y)` (`r_eq`), `t` is transcendental
(`transcendental_t`), `y³ = t⁶ + 9t³ + 27` (`model_y`) and `ℂ(t, y)` is the whole function field
(`adjoin_eq_top`, by the nine independent products in `L(2D)`). On `ℍ`, `t = 3η(27τ)/η(3τ)` and
`y = 3η(9τ)⁴/(η(3τ)³η(27τ))`. -/

namespace Paper60.OpusBases.X81

open TauCeti TauCeti.RiemannSurface Polynomial
open scoped IntermediateField

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L81 = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus81)

theorem finite_field : Finite (L81 ≃ₐ[ℂ] L81) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)

theorem r_zero_ne : r 0 ≠ 0 := r_independent.ne_zero 0

/-- `t = x₁/u`. -/
def t : L81 := r 1 / r 0

/-- `y = Y/u`. -/
def yy : L81 := r 3 / r 0

theorem r_eq_one : r 1 = t * r 0 := by
  rw [t, div_mul_cancel₀ _ r_zero_ne]

theorem r_eq_two : r 2 = t ^ 2 * r 0 := by
  apply mul_left_cancel₀ r_zero_ne
  rw [r_quad, t, div_pow]
  field_simp [r_zero_ne]

theorem r_eq_three : r 3 = yy * r 0 := by
  rw [yy, div_mul_cancel₀ _ r_zero_ne]

theorem transcendental_t : Transcendental ℂ t := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  rintro ⟨c, hc⟩
  have h := Fintype.linearIndependent_iff.mp r_independent ![-c, 1, 0, 0]
  have hsum : ∑ i, (![-c, 1, 0, 0] : Fin 4 → ℂ) i • r i = 0 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero, one_smul]
    rw [r_eq_one, ← hc, Algebra.smul_def, map_neg]
    ring
  have := h hsum 1
  simp at this

theorem model_y : yy ^ 3 = aeval t gC := by
  have h := r_cubic
  rw [r_eq_one, r_eq_two, r_eq_three] at h
  have h' : (yy ^ 3 - (t ^ 6 + 9 * t ^ 3 + 27)) * r 0 ^ 3 = 0 := by
    linear_combination h
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (pow_ne_zero 3 r_zero_ne))
  rw [e]
  simp [gC, sexZ, map_ofNat]

theorem r_mem_adjoin (i : Fin 4) : r i ∈ ℂ⟮t, yy⟯ := by
  have ht : t ∈ ℂ⟮t, yy⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hy : yy ∈ ℂ⟮t, yy⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have h1 : r 1 ∈ ℂ⟮t, yy⟯ := by rw [r_one]; exact IntermediateField.natCast_mem _ 3
  have ht0 : t ≠ 0 := fun h ↦ transcendental_t (by rw [h]; exact isAlgebraic_zero)
  have h0 : r 0 ∈ ℂ⟮t, yy⟯ := by
    have : r 0 = r 1 / t := by rw [r_eq_one, mul_div_cancel_left₀ _ ht0]
    rw [this]
    exact IntermediateField.div_mem _ h1 ht
  fin_cases i
  · exact h0
  · exact h1
  · change r 2 ∈ _
    rw [r_eq_two]
    exact IntermediateField.mul_mem _ (pow_mem ht 2) h0
  · change r 3 ∈ _
    rw [r_eq_three]
    exact IntermediateField.mul_mem _ hy h0

/-- **`ℂ(t, y)` is the whole function field.** -/
theorem adjoin_eq_top : ℂ⟮t, yy⟯ = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField
    _ products_r_independent (by simp) (add_nonneg poles_nonneg poles_nonneg)
    (fun j => mul_mem_riemannRochSpace_add (r_mem (pairs j).1) (r_mem (pairs j).2))
  · norm_num [Divisor.degree_add, poles_degree]
  · exact fun j => IntermediateField.mul_mem _ (r_mem_adjoin _) (r_mem_adjoin _)

end

end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.model_y
#print axioms Paper60.OpusBases.X81.adjoin_eq_top
#print axioms Paper60.OpusBases.X81.transcendental_t
