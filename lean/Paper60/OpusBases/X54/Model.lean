import Paper60.OpusBases.X54.Sections
import Paper60.OpusBases.X54.Dichotomy
import Paper60.Level63CanonicalFieldGeneration
import Paper60.X0Batch.Genera

/-! # The bicyclic trigonal model of X₀(54)

With the canonical coordinates `r = (y₀, y₁, y₂, y₃)/y₁` of `X54.Sections`, put `t = r₁/r₀`
and `w = r₂/r₀`. Then `r = r₀ · (1, t, w, tw)`, `w` is transcendental (`transcendental_w`),
`t³(w³ − 8) + w³ + 1 = 0` (`curve`) and `ℂ(w, t)` is the whole function field (`adjoin_eq_top`). -/

namespace Paper60.OpusBases.X54

open TauCeti TauCeti.RiemannSurface Polynomial
open scoped IntermediateField

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L54 = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus54)

theorem finite_field : Finite (L54 ≃ₐ[ℂ] L54) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)

theorem r_zero_ne : r 0 ≠ 0 := r_independent.ne_zero 0

/-- `t = y₁/y₀`. -/
def t : L54 := r 1 / r 0

/-- `w = y₂/y₀`. -/
def w : L54 := r 2 / r 0

theorem r_eq_one : r 1 = t * r 0 := by
  rw [t, div_mul_cancel₀ _ r_zero_ne]

theorem r_eq_two : r 2 = w * r 0 := by
  rw [w, div_mul_cancel₀ _ r_zero_ne]

theorem r_eq_three : r 3 = t * w * r 0 := by
  apply mul_left_cancel₀ r_zero_ne
  rw [r_quad, r_eq_one, r_eq_two]
  ring

theorem transcendental_w : Transcendental ℂ w := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  rintro ⟨c, hc⟩
  have h := Fintype.linearIndependent_iff.mp r_independent ![-c, 0, 1, 0]
  have hsum : ∑ i, (![-c, 0, 1, 0] : Fin 4 → ℂ) i • r i = 0 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero, one_smul]
    rw [r_eq_two, ← hc, Algebra.smul_def, map_neg]
    ring
  have := h hsum 2
  simp at this

/-- **The curve** `t³(w³ − 8) + w³ + 1 = 0`. -/
theorem curve : t ^ 3 * (w ^ 3 - 8) + w ^ 3 + 1 = 0 := by
  have h := r_cubic
  rw [r_eq_one, r_eq_two, r_eq_three] at h
  have h' : (t ^ 3 * (w ^ 3 - 8) + w ^ 3 + 1) * r 0 ^ 3 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero 3 r_zero_ne)

theorem t_ne_zero : t ≠ 0 := fun h ↦ t_not_mem transcendental_w curve (h ▸ zero_mem _)

theorem r_mem_adjoin (i : Fin 4) : r i ∈ ℂ⟮w, t⟯ := by
  have ht : t ∈ ℂ⟮w, t⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hw : w ∈ ℂ⟮w, t⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have h1 : r 1 ∈ ℂ⟮w, t⟯ := by rw [r_one]; exact one_mem _
  have h0 : r 0 ∈ ℂ⟮w, t⟯ := by
    have : r 0 = r 1 / t := by rw [r_eq_one, mul_div_cancel_left₀ _ t_ne_zero]
    rw [this]
    exact div_mem h1 ht
  fin_cases i
  · exact h0
  · exact h1
  · change r 2 ∈ _
    rw [r_eq_two]
    exact mul_mem hw h0
  · change r 3 ∈ _
    rw [r_eq_three]
    exact mul_mem (mul_mem ht hw) h0

/-- **`ℂ(w, t)` is the whole function field.** -/
theorem adjoin_eq_top : ℂ⟮w, t⟯ = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField
    _ products_r_independent (by simp) (add_nonneg poles_nonneg poles_nonneg)
    (fun j => mul_mem_riemannRochSpace_add (r_mem (pairs j).1) (r_mem (pairs j).2))
  · norm_num [Divisor.degree_add, poles_degree]
  · exact fun j => mul_mem (r_mem_adjoin _) (r_mem_adjoin _)

end

end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.curve
#print axioms Paper60.OpusBases.X54.adjoin_eq_top
#print axioms Paper60.OpusBases.X54.transcendental_w
