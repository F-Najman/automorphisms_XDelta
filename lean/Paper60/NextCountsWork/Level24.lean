import Paper60.NextCountsWork.L24Reduce
import Paper60.NextCountsWork.L24Genus
import Paper60.NextCountsWork.QuarticGlue

/-! # Table 1, row 1 (`X_Δ(24)`, `Δ = (entries 1).subgroup`): the three plane-curve inputs

The endpoint `table1_row1_full_aut` is in `Level24A.lean`. The three plane-curve inputs of `L24Reduce.table1_row1_full_aut_of_inputs` are discharged here:

* `hgen24` — `QuarticGlue.adjoin_eq_top_of_smoothQuartic` (plane genus three, Hurwitz) with
  `L24Genus.genus_K_lt_five` (at least nine cusps, so `g(X_Δ(24)) ≤ 4`);
* `hrank24` — `TauCeti.finrank_adjoin_sub_mul_eq_of_isHomogeneous` at the centre `(0 : 1 : 0)`,
  which is off the curve (`GP(0, 1, 0) = i`);
* `hlin24` — `QuarticGlue.exists_linear_of_smoothQuartic` (canonical line sections).

All plane-curve theory is Tau Ceti rev `0f7badd`, compiled from the copies in `TC/`. -/

namespace Paper60

open MvPolynomial TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped IntermediateField

namespace L24

theorem k24_genus_lt : TauCeti.genus ℂ K24 < 5 :=
  L24Genus.genus_K_lt_five D24 L24Genus.row1_index L24Genus.row1_neg_one

theorem k24_isFunctionField : IsFunctionField ℂ K24 := MeromorphicFunction.isFunctionField

theorem k24_isIntegrallyClosedIn : IsIntegrallyClosedIn ℂ K24 :=
  isIntegrallyClosedIn_of_isAlgClosed

theorem hgen24 : ℂ⟮rX / rT, rS / rT⟯ = ⊤ :=
  QuarticGlue.adjoin_eq_top_of_smoothQuartic k24_isFunctionField
    k24_isIntegrallyClosedIn k24_genus_lt GP_isHomogeneous GP_smooth model24.1
    model24.2.1

theorem hrank24 : Module.finrank ℂ⟮rX / rT⟯ K24 = 4 := by
  have h := finrank_adjoin_sub_mul_eq_of_isHomogeneous (K := ℂ) GP_isHomogeneous GP_smooth
    model24.1 hgen24 model24.2.1 (c := 0) (by simp [GP])
  rw [map_zero, zero_mul, sub_zero] at h
  exact h

theorem hlin24 (σ : K24 ≃ₐ[ℂ] K24) : ∃ h : K24, h ≠ 0 ∧
    ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
      ![σ (rX / rT), σ (rS / rT), 1] = h • (B.map (algebraMap ℂ K24)).mulVec ![rX / rT, rS / rT, 1] :=
  QuarticGlue.exists_linear_of_smoothQuartic k24_isFunctionField
    k24_isIntegrallyClosedIn GP_isHomogeneous GP_smooth model24.1 model24.2.2.2 hgen24
    model24.2.1 σ

end L24

end Paper60

#print axioms Paper60.L24.hgen24
#print axioms Paper60.L24.hrank24
#print axioms Paper60.L24.hlin24
