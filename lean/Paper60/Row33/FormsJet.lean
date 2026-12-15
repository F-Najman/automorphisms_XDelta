import Paper60.Row33.FormsEuler
import Paper60.Row33.FormsModular

/-! # The 97 coefficients used in the weight-twelve Sturm check -/

namespace Paper60.Row33
open TauCeti UpperHalfPlane

theorem qExpansion_etaForm (i : Fin 5) (n : Fin 97) :
    PowerSeries.coeff n.val (qExpansion 1 (etaForm i)) = (jet i n : ℂ) := by
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_eta_periods (6 : ℤ)
  have hc k : PowerSeries.coeff n.val (L (etaPiece k)) = (etaJet k n.val : ℂ) := by
    change PowerSeries.coeff n.val (qExpansion 1 (etaPiece k)) = _
    rw [qExpansion_etaPiece, PowerSeries.coeff_map, etaJet_coeff k n]
    rfl
  change PowerSeries.coeff n.val (L (etaForm i)) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (etaJet_mat i n)
  push_cast at he
  simp only [etaForm, map_sum, map_smul, hc, smul_eq_mul]
  rw [he, inv_mul_cancel_left₀ (by norm_num : (1584 : ℂ) ≠ 0)]

end Paper60.Row33
