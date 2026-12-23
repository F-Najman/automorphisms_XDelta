import Paper60.Row33.FormsBase
import Paper60.Row33.FormsCancellation
import TauCeti.NumberTheory.ModularForms.WeakForm

/-! # The five canonical sections on the intermediate curve of level 33

The relation check is a separate step. Given the identities on the upper
half-plane, division by the square of the middle product lowers the weight
to two. The quadrics imply vanishing at every cusp in every integral chart.
-/

namespace Paper60.Row33

open TauCeti Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

private def reduced (i : Fin 5) : ℍ → ℂ :=
  (etaForm i : ℍ → ℂ) / (denom : ℍ → ℂ) ^ 2

private theorem reduced_slash (i : Fin 5) (s : SL(2, ℤ)) :
    (reduced i ∣[(2 : ℤ)] s) =
      ((etaForm i : ℍ → ℂ) ∣[(6 : ℤ)] s) / ((denom : ℍ → ℂ) ∣[(2 : ℤ)] s) ^ 2 := by
  rw [← ModularForm.pow_slash_SL2, ← ModularForm.div_slash_SL2]
  rfl

private theorem reduced_first (i : Fin 3) :
    reduced (i.castLE (by decide : 3 ≤ 5)) = ⇑(baseForm i) := by
  funext τ
  simp only [reduced, Pi.div_apply, Pi.pow_apply]
  rw [etaForm_first_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ (denom_ne_zero τ))]

private theorem reduced_first_cusp (i : Fin 3) (s : SL(2, ℤ)) :
    IsZeroAtImInfty (reduced (i.castLE (by decide : 3 ≤ 5)) ∣[(2 : ℤ)] s) := by
  rw [reduced_first]
  exact CuspFormClass.zero_at_infty_slash (baseForm i) s

variable (h : ∀ τ : ℍ, quadrics (fun i => etaForm i τ))

include h in
private theorem reduced_cusp (i : Fin 5) (s : SL(2, ℤ)) :
    IsZeroAtImInfty (reduced i ∣[(2 : ℤ)] s) := by
  refine tendsto_of_quadrics (x := fun j => reduced j ∣[(2 : ℤ)] s) ?_
    (reduced_first_cusp 0 s) (reduced_first_cusp 1 s) (reduced_first_cusp 2 s) i
  intro τ
  simp only [ModularForm.SL_slash_apply, reduced, div_eq_mul_inv]
  exact quadrics_scale (quadrics_scale (h (s • τ)) _) _

/-- All five weight-two cusp forms, conditional only on the pointwise
identities of the five weight-six numerators. -/
def etaCuspForm (i : Fin 5) : CuspForm G33 2 where
  toFun := reduced i
  slash_action_eq' A hA := by
    obtain ⟨s, hs, rfl⟩ := hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash, reduced_slash,
      (ModularFormClass.isWeakForm (Γ := gammaDelta 33 D) (etaForm i)).slash_eq _ hs,
      (ModularFormClass.isWeakForm (Γ := gammaDelta 33 D) denom).slash_eq _ hs]
    rfl
  holo' := (ModularFormClass.holo (etaForm i)).div
    ((ModularFormClass.holo denom).pow 2) (fun τ => pow_ne_zero _ (denom_ne_zero τ))
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun s _ => reduced_cusp h i s

theorem etaCuspForm_apply (i : Fin 5) (τ : ℍ) :
    etaCuspForm h i τ = etaForm i τ / denom τ ^ 2 := rfl

theorem etaCuspForm_one : etaCuspForm h 1 = denom := by
  ext τ
  exact congrFun (reduced_first 1) τ

end
end Paper60.Row33
