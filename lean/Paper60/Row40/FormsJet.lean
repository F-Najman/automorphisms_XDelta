import Paper60.Row40.FormsEuler
import Paper60.Row40.FormsModular

/-! # The 49 coefficients used in the weight-four Sturm check -/

namespace Paper60.Row40
open TauCeti UpperHalfPlane

theorem qExpansion_etaForm (i : Fin 5) (n : Fin 49) :
    PowerSeries.coeff n.val (qExpansion 1 (etaForm i)) = (jet i n : ℂ) := by
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_eta_periods (2 : ℤ)
  have hc k : PowerSeries.coeff n.val (L (etaPiece k : ModularForm G40 2)) = (etaJet k n.val : ℂ) := by
    change PowerSeries.coeff n.val (qExpansion 1 (etaPiece k)) = _
    rw [qExpansion_etaPiece, PowerSeries.coeff_map, etaJet_coeff k n]
    rfl
  change PowerSeries.coeff n.val (L (etaForm i)) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (etaJet_mat i n)
  push_cast at he
  have hm : etaForm i = ∑ j, (etaMatrix i j : ℂ) • (etaPiece j : ModularForm G40 2) := by
    ext τ
    let e : CuspForm G40 2 →ₗ[ℂ] ℂ :=
      { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    let g : ModularForm G40 2 →ₗ[ℂ] ℂ :=
      { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change e (etaCuspForm i) = g (∑ j, (etaMatrix i j : ℂ) • (etaPiece j : ModularForm G40 2))
    simp only [etaCuspForm, map_sum, map_smul]
    rfl
  simp only [hm, map_sum, map_smul, hc, smul_eq_mul]
  simpa only [one_mul] using he

end Paper60.Row40
