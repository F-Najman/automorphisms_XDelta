import Paper60.Row30.FormsCancellation
import Paper60.Row30.Jets

/-! # Five weight-two cusp forms for the genus-five curve at level 30 -/

namespace Paper60.Row30

open Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

/-- All five eta combinations satisfy the quadrics before changing to
cusp-form coordinates. -/
theorem etaForm_quadrics (τ : ℍ) : quadrics (change (fun i => etaForm i τ)) :=
  eval_relations etaForm qExpansion_etaForm τ

/-- The three eta quotients and two differences as actual cusp forms on
the intermediate group from Table 1, row 8. -/
noncomputable def etaCuspForm (i : Fin 5) : CuspForm G30 2 where
  toSlashInvariantForm := (etaForm i).toSlashInvariantForm
  holo' := (etaForm i).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun s _ => etaForm_zero_at_cusps_of_quadrics etaForm_quadrics s i

theorem coe_etaCuspForm (i : Fin 5) : ⇑(etaCuspForm i) = ⇑(etaForm i) := rfl

/-- The complete q-expansion in the width-one parameter. -/
theorem qExpansion_etaCuspForm (i : Fin 5) :
    qExpansion 1 (etaCuspForm i) = (formSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaForm i

theorem etaCuspForm_ne_zero (z : ℍ) : etaCuspForm 0 z ≠ 0 :=
  TauCeti.ModularForm.etaQuotient_ne_zero 30 (etaExponent 0) z.im_pos

/-- The denominator of our canonical ratios has order three at the cusps
of denominators 1 and 15 and order one at all other cusps. -/
theorem etaCuspForm_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 30 s : ℝ) ((etaCuspForm 0 : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (↑(if (30 : ℕ).gcd (s 1 0).natAbs ∈ ({1, 15} : Finset ℕ) then 3 else 1 : ℕ) : ℕ∞) :=
  etaForm_order s

end Paper60.Row30
