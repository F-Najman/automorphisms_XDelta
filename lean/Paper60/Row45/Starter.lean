import Paper60.NearHurwitzWork.Level45

/-! A starter for Table 1, zero-based row 20.
The algebra below is independent of the still open cusp-form and faithfulness steps. -/

set_option autoImplicit false

namespace Paper60.Row45

open Paper60.NearHurwitzWork.L45
open Matrix
noncomputable section

/-- The diagonalized quadrics in the order (Z₀, Z₁, Z₂, u, v). -/
def net (w : ℂ) (t : Fin 3 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![t 0, 0, 0, 0, 0;
     0, t 1, 0, 0, 0;
     0, 0, t 2, 0, 0;
     0, 0, 0, -(t 0 + w^2*t 1 + w*t 2), t 0 + t 1 + t 2;
     0, 0, 0, t 0 + t 1 + t 2, -5*(t 0 + w*t 1 + w^2*t 2)]

def conic (a b c : ℂ) : ℂ :=
  4*(a^2 + b^2 + c^2) - 7*(a*b + b*c + c*a)

/-- If r is a cube root of unity, this one calculation treats all three
linear combinations of the original quadrics. It works in the function field too. -/
theorem rotated_relation {K : Type*} [Field K] (r x y z u v : K) (hr : r ^ 3 = 1)
    (h₁ : x^2 + 4*y*z = u^2) (h₂ : x*y + 2*z^2 = -(u*v))
    (h₃ : y^2 + 4*x*z = 5*v^2) :
    (r * (x + r*y + 2*r^2*z))^2 = r^2*u^2 - 2*u*v + 5*r*v^2 := by
  calc
    _ = r^2*(x^2 + 4*y*z) + 2*(x*y + 2*z^2) + r*(y^2 + 4*x*z) := by
      linear_combination (2*x*y + 4*z^2*(r^3 + 1) + r*(y^2+4*x*z) + 4*r^2*y*z) * hr
    _ = _ := by rw [h₁, h₂, h₃]; ring

/-- Each projective coordinate line occurs once and the remaining factor is a conic. -/
theorem det_net (w : ℂ) (hw : w^2 + w + 1 = 0) (t : Fin 3 → ℂ) :
    (net w t).det = t 0 * t 1 * t 2 * conic (t 0) (t 1) (t 2) := by
  have h : 5 * (t 0 + w^2*t 1 + w*t 2) * (t 0 + w*t 1 + w^2*t 2)
      - (t 0 + t 1 + t 2)^2 = conic (t 0) (t 1) (t 2) := by
    unfold conic
    linear_combination 5*(t 0*t 1 + t 0*t 2 + (w^2-w+1)*t 1*t 2
      + (w-1)*(t 1^2+t 2^2)) * hw
  rw [← h, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net]
  norm_num [Fin.succAbove, Fin.predAbove]
  ring

theorem conic_nonsingular :
    (!![8,-7,-7; -7,8,-7; -7,-7,8] : Matrix (Fin 3) (Fin 3) ℂ).det = -1350 := by
  norm_num [Matrix.det_fin_three]

/-- Supply the one upper bound and the existing modular count gives the complete row. -/
theorem row20_of_field_bound (hb : Nat.card (K45 ≃ₐ[ℂ] K45) ≤ 48) :
    let r := NormalizerLean.Table1.entries (20 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 48 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  have hc : Nat.card (Analytic.Aut H) = 48 := by
    apply le_antisymm
    · rwa [card_aut_eq_card_fieldAut]
    · rw [← modular_card]
      exact Finite.card_subtype_le _
  refine ⟨genus_H, hc, ?_⟩
  change ∀ a : Analytic.Aut H, Analytic.IsModular a
  intro a
  by_contra hn
  have hlt : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} < Nat.card (Analytic.Aut H) :=
    Finite.card_subtype_lt hn
  rw [modular_card, hc] at hlt
  exact lt_irrefl _ hlt

end
end Paper60.Row45

#print axioms Paper60.Row45.rotated_relation
#print axioms Paper60.Row45.det_net
#print axioms Paper60.Row45.conic_nonsingular
#print axioms Paper60.Row45.row20_of_field_bound
