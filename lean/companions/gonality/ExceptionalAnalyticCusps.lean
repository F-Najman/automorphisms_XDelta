import ExceptionalCusps
import Paper60.CompactCurve
import Paper60.NormalizerOrder
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count

/-! The 64 residue witnesses lift to distinct cusps of the complex curve at level 630. -/

namespace Paper60.ExceptionalCusps

open Matrix Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

noncomputable section

private abbrev H := gammaDelta 630 deltaFive

private def residueColumn (g : SL(2, ℤ)) : ZMod 630 × ZMod 630 :=
  (g 0 0, g 1 0)

private theorem exists_lift_column (i : CuspLabel) :
    ∃ g : SL(2, ℤ), residueColumn g = cuspRep i := by
  obtain ⟨x, y, hxy⟩ := cuspRep_primitive i
  let A : SL(2, ZMod 630) := ⟨!![(cuspRep i).1, -y; (cuspRep i).2, x], by
    simp only [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, neg_mul, sub_neg_eq_add]
    simpa only [mul_comm] using hxy⟩
  obtain ⟨g, hg⟩ := map_intCast_zmod_surjective (d := 630) (n := Fin 2) A
  refine ⟨g, Prod.ext ?_ ?_⟩
  · exact congrArg (fun U : SL(2, ZMod 630) => U 0 0) hg
  · exact congrArg (fun U : SL(2, ZMod 630) => U 1 0) hg

private theorem residueColumn_mul_of_mem {h : SL(2, ℤ)} (hh : h ∈ H) (g : SL(2, ℤ)) :
    CuspBorelRel (residueColumn g) (residueColumn (h * g)) := by
  obtain ⟨h10, d, hd, hd11⟩ := mem_gammaDelta_entries_iff.mp hh
  have hdet := congrArg (Int.castRingHom (ZMod 630)) h.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [map_sub, map_mul, map_one] at hdet
  change (h 0 0 : ZMod 630) * (h 1 1 : ZMod 630) -
    (h 0 1 : ZMod 630) * (h 1 0 : ZMod 630) = 1 at hdet
  rw [h10, mul_zero, sub_zero] at hdet
  have hsq : reductionFive ((h 1 1 : ℤ) : ZMod 630) ^ 2 = 1 := by
    rw [← hd11]
    exact hd
  refine ⟨h 1 1, h 0 0, h 0 1, by simpa only [mul_comm] using hdet, hsq, ?_, ?_⟩
  all_goals
    simp [residueColumn, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h10]

private theorem residueColumn_related_of_cusp_eq {g g' : SL(2, ℤ)}
    (heq : H.cuspOrbitOfSL2Z g = H.cuspOrbitOfSL2Z g') :
    CuspBorelRel (residueColumn g) (residueColumn g') := by
  obtain ⟨h, hh, M, hM, rfl⟩ := H.exists_eq_mul_mul_of_cuspOrbitOfSL2Z_eq heq
  have hdet := M.det_coe
  rw [Matrix.det_fin_two, hM, mul_zero, sub_zero] at hdet
  obtain ⟨hs, _⟩ | ⟨hs, _⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hdet
  · have hcol : residueColumn (h * g * M) = residueColumn (h * g) := by
      apply Prod.ext
      all_goals
        simp [residueColumn, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hM, hs]
    rw [hcol]
    exact residueColumn_mul_of_mem hh g
  · have hneg : -h ∈ H := by
      have hminus : (-1 : SL(2, ℤ)) ∈ H :=
        (neg_one_mem_gammaDelta_iff 630 deltaFive).mpr neg_one_mem_deltaFive
      simpa using H.mul_mem hminus hh
    have hcol : residueColumn (h * g * M) = residueColumn ((-h) * g) := by
      apply Prod.ext
      all_goals
        simp [residueColumn, coe_mul, coe_neg, Matrix.mul_apply, Fin.sum_univ_two, hM, hs]
    rw [hcol]
    exact residueColumn_mul_of_mem hneg g

private def liftColumn (i : CuspLabel) : SL(2, ℤ) :=
  Classical.choose (exists_lift_column i)

private theorem residueColumn_liftColumn (i : CuspLabel) :
    residueColumn (liftColumn i) = cuspRep i :=
  Classical.choose_spec (exists_lift_column i)

/-- The displayed residue columns give 64 different cusp orbits of the actual modular group. -/
def analyticCuspOrbitEmbedding : CuspLabel ↪ (Analytic.projectiveGroup H).CuspOrbit where
  toFun i := H.cuspOrbitOfSL2Z (liftColumn i)
  inj' := by
    intro i j h
    have hr := residueColumn_related_of_cusp_eq h
    rw [residueColumn_liftColumn, residueColumn_liftColumn] at hr
    exact cuspRep_separated hr

/-- The resulting points in the compact complex modular curve are all actual cusp points. -/
def analyticCuspPointEmbedding : CuspLabel ↪ Analytic.Curve H where
  toFun i := Subgroup.CompactifiedQuotient.ofCusp (analyticCuspOrbitEmbedding i)
  inj' := fun _ _ h => analyticCuspOrbitEmbedding.injective
    (Subgroup.CompactifiedQuotient.ofCusp.inj h)

theorem sixtyFour_le_analyticCuspCount :
    64 ≤ Nat.card (Analytic.projectiveGroup H).CuspOrbit := by
  rw [← card_labels, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ analyticCuspOrbitEmbedding.injective

private abbrev H₀ := CongruenceSubgroup.Gamma0 630
private abbrev G := Analytic.projectiveGroup H
private abbrev G₀ := Analytic.projectiveGroup H₀

private theorem index_in_G₀ : G.relIndex G₀ = 2 := by
  have hc : Subgroup.center SL(2, ℤ) ≤ H :=
    Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr
      ((neg_one_mem_gammaDelta_iff 630 deltaFive).mpr neg_one_mem_deltaFive)
  have hc₀ : Subgroup.center SL(2, ℤ) ≤ H₀ := hc.trans (gammaDelta_le_gamma0 630 deltaFive)
  change (H.map sl2zToPSL2R).relIndex (H₀.map sl2zToPSL2R) = 2
  rw [Subgroup.relIndex_map_map, sl2zToPSL2R_ker, sup_eq_left.mpr hc, sup_eq_left.mpr hc₀]
  change (gammaDelta 630 deltaFive).relIndex H₀ = 2
  rw [gammaDelta_eq_normalizerLean, NormalizerLean.relindex_GammaDelta', deltaFive_index]

private theorem gammaZero_cusp_count : Nat.card G₀.CuspOrbit = 32 := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

/-- Each of the 32 cusps of the base curve has at most two cusps above it. Together with the
lifted witnesses, this gives the exact number of cusps of the complex curve. -/
theorem analyticCuspCount_eq :
    Nat.card (Analytic.projectiveGroup H).CuspOrbit = 64 := by
  classical
  have h : G ≤ G₀ := Subgroup.map_mono (gammaDelta_le_gamma0 630 deltaFive)
  let : G.IsFiniteRelIndex G₀ := ⟨by rw [index_in_G₀]; decide⟩
  let f := Subgroup.cuspOrbitMap h
  have hbound (C : G₀.CuspOrbit) : Nat.card {D : G.CuspOrbit // f D = C} ≤ 2 := by
    obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
    rw [Nat.card_congr (Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber h _)]
    simp only [Subgroup.cuspOrbitMk_val]
    exact (Nat.card_le_card_of_surjective _ (cosetToOrbitRelMapFiber_surjective h (c : OnePoint ℝ))).trans
      index_in_G₀.le
  let : Fintype G₀.CuspOrbit := Fintype.ofFinite _
  have (C : G₀.CuspOrbit) : Finite {D : G.CuspOrbit // f D = C} :=
    Subgroup.finite_fiber_cuspOrbitMap h C
  apply le_antisymm _ sixtyFour_le_analyticCuspCount
  calc
    Nat.card G.CuspOrbit = ∑ C : G₀.CuspOrbit, Nat.card {D : G.CuspOrbit // f D = C} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    _ ≤ ∑ _C : G₀.CuspOrbit, 2 := Finset.sum_le_sum fun C _ => hbound C
    _ = 64 := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        gammaZero_cusp_count]

#print axioms analyticCuspOrbitEmbedding
#print axioms analyticCuspPointEmbedding
#print axioms sixtyFour_le_analyticCuspCount
#print axioms analyticCuspCount_eq

end

end Paper60.ExceptionalCusps
