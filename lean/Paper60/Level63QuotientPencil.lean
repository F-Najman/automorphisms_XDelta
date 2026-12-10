import Paper60.Level63QuotientDegree

/-! The two sextic sections defining the quotient pencil, with the common
denominator 16 cleared. Each monomial is stored as its six coordinate indices. -/

namespace Paper60.Level63.QuotientPencil
open CanonicalQExpansion MvPolynomial TauCeti
open scoped BigOperators

def numeratorTerms : Fin 31 → ℤ × (Fin 6 → Fin 9) :=
  ![(16, ![0, 0, 0, 0, 0, 0]),
    (192, ![1, 1, 1, 1, 1, 1]),
    (5696, ![1, 1, 1, 2, 2, 2]),
    (-6336, ![2, 2, 2, 2, 2, 2]),
    (-45600, ![2, 2, 2, 3, 3, 3]),
    (144320, ![3, 3, 3, 3, 3, 3]),
    (-487776, ![3, 3, 3, 4, 4, 4]),
    (673632, ![4, 4, 4, 4, 4, 4]),
    (-3377664, ![4, 4, 4, 4, 4, 6]),
    (9142416, ![4, 4, 4, 5, 5, 5]),
    (-42361152, ![4, 4, 5, 5, 5, 6]),
    (58891616, ![5, 5, 5, 5, 5, 5]),
    (-128965728, ![5, 5, 5, 6, 6, 6]),
    (-4120472697, ![5, 5, 7, 7, 7, 7]),
    (-815820432, ![5, 6, 6, 6, 7, 7]),
    (-4254997384, ![5, 6, 6, 7, 7, 8]),
    (30152702959, ![5, 6, 7, 7, 8, 8]),
    (10144750030, ![5, 7, 7, 7, 7, 7]),
    (-25212445828, ![5, 7, 7, 8, 8, 8]),
    (-406532784, ![6, 6, 6, 6, 6, 6]),
    (1812781332, ![6, 6, 6, 6, 6, 8]),
    (-4764406640, ![6, 6, 6, 6, 8, 8]),
    (2453503461, ![6, 6, 6, 7, 7, 7]),
    (16337816164, ![6, 6, 6, 8, 8, 8]),
    (-3138587202, ![6, 6, 7, 7, 7, 8]),
    (-52484340576, ![6, 6, 8, 8, 8, 8]),
    (-23970305125, ![6, 7, 7, 7, 8, 8]),
    (61053160228, ![6, 8, 8, 8, 8, 8]),
    (-7585920824, ![7, 7, 7, 7, 7, 7]),
    (31187960902, ![7, 7, 7, 8, 8, 8]),
    (-23253237596, ![8, 8, 8, 8, 8, 8])]

def denominatorTerms : Fin 31 → ℤ × (Fin 6 → Fin 9) :=
  ![(16, ![0, 0, 0, 1, 1, 1]),
    (-48, ![1, 1, 1, 1, 1, 1]),
    (-48, ![1, 1, 1, 2, 2, 2]),
    (-160, ![2, 2, 2, 2, 2, 2]),
    (96, ![2, 2, 2, 3, 3, 3]),
    (2352, ![3, 3, 3, 3, 3, 3]),
    (-10528, ![3, 3, 3, 4, 4, 4]),
    (11616, ![4, 4, 4, 4, 4, 4]),
    (-53952, ![4, 4, 4, 4, 4, 6]),
    (143408, ![4, 4, 4, 5, 5, 5]),
    (-628272, ![4, 4, 5, 5, 5, 6]),
    (736272, ![5, 5, 5, 5, 5, 5]),
    (-1296912, ![5, 5, 5, 6, 6, 6]),
    (-51549165, ![5, 5, 7, 7, 7, 7]),
    (-11773968, ![5, 6, 6, 6, 7, 7]),
    (-55022796, ![5, 6, 6, 7, 7, 8]),
    (377310071, ![5, 6, 7, 7, 8, 8]),
    (126917190, ![5, 7, 7, 7, 7, 7]),
    (-315116224, ![5, 7, 7, 8, 8, 8]),
    (-5649024, ![6, 6, 6, 6, 6, 6]),
    (25031760, ![6, 6, 6, 6, 6, 8]),
    (-65115284, ![6, 6, 6, 6, 8, 8]),
    (31568093, ![6, 6, 6, 7, 7, 7]),
    (229924348, ![6, 6, 6, 8, 8, 8]),
    (-35308330, ![6, 6, 7, 7, 7, 8]),
    (-698788824, ![6, 6, 8, 8, 8, 8]),
    (-300624117, ![6, 7, 7, 7, 8, 8]),
    (790244728, ![6, 8, 8, 8, 8, 8]),
    (-94909656, ![7, 7, 7, 7, 7, 7]),
    (389992926, ![7, 7, 7, 8, 8, 8]),
    (-296164844, ![8, 8, 8, 8, 8, 8])]

noncomputable section

def form (a : Fin 31 → ℤ × (Fin 6 → Fin 9)) : MvPolynomial (Fin 9) ℂ :=
  ∑ r, C ((a r).1 : ℂ) * ∏ j, X ((a r).2 j)

theorem form_homogeneous (a : Fin 31 → ℤ × (Fin 6 → Fin 9)) :
    (form a).IsHomogeneous 6 := by
  apply IsHomogeneous.sum
  intro r _
  have h := (isHomogeneous_C (Fin 9) ((a r).1 : ℂ)).mul
    (IsHomogeneous.prod Finset.univ (fun j ↦ X ((a r).2 j)) (fun _ ↦ 1)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 6))) ↦ isHomogeneous_X ℂ ((a r).2 j)))
  simpa using h

private def weight (a : Fin 6 → Fin 9) : ℤ :=
  ∑ j, ((leading (a j)).val - 3 : ℤ)

private def termValue (a : ℤ × (Fin 6 → Fin 9)) : CoverField :=
  algebraMap ℂ CoverField (a.1 : ℂ) * ∏ j, ratioCoord (a.2 j)

private theorem term_ne_zero (a : ℤ × (Fin 6 → Fin 9)) (ha : a.1 ≠ 0) : termValue a ≠ 0 := by
  apply mul_ne_zero
  · exact (map_ne_zero (algebraMap ℂ CoverField)).mpr (Int.cast_ne_zero.mpr ha)
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ratio_ne_zero _

private theorem term_order (a : ℤ × (Fin 6 → Fin 9)) (ha : a.1 ≠ 0) :
    infinityPlace.ord (termValue a) = weight a.2 := by
  rw [termValue, infinityPlace.ord_mul
    ((map_ne_zero (algebraMap ℂ CoverField)).mpr (Int.cast_ne_zero.mpr ha))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ratio_ne_zero _), infinityPlace.ord_algebraMap,
    zero_add, infinityPlace.ord_prod _ (fun _ _ ↦ ratio_ne_zero _)]
  simp [weight, ratio_ord]

theorem eval_form (a : Fin 31 → ℤ × (Fin 6 → Fin 9)) :
    aeval ratioCoord (form a) = ∑ r, termValue (a r) := by
  simp [form, termValue]

private theorem eval_data (a : Fin 31 → ℤ × (Fin 6 → Fin 9)) (m : ℤ)
    (hc : ∀ i, (a i).1 ≠ 0) (hm : weight (a 0).2 = m)
    (ht : ∀ i, i ≠ 0 → m < weight (a i).2) :
    aeval ratioCoord (form a) ≠ 0 ∧ infinityPlace.ord (aeval ratioCoord (form a)) = m := by
  have h i (_ : i ∈ (Finset.univ : Finset (Fin 31))) (hi : i ≠ 0) :
      infinityPlace.ord (termValue (a 0)) < infinityPlace.ord (termValue (a i)) := by
    rw [term_order _ (hc _), hm, term_order _ (hc _)]
    exact ht i hi
  rw [eval_form]
  exact ⟨infinityPlace.sum_ne_zero_of_forall_ord_lt (Finset.mem_univ _) (term_ne_zero _ (hc _)) h,
    (infinityPlace.ord_sum_eq_of_forall_lt (f := fun i ↦ termValue (a i)) (Finset.mem_univ (0 : Fin 31)) (term_ne_zero _ (hc _)) h).trans
      ((term_order _ (hc _)).trans hm)⟩

theorem numerator_at_infty : aeval ratioCoord (form numeratorTerms) ≠ 0 ∧
    infinityPlace.ord (aeval ratioCoord (form numeratorTerms)) = -12 :=
  eval_data _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem denominator_at_infty : aeval ratioCoord (form denominatorTerms) ≠ 0 ∧
    infinityPlace.ord (aeval ratioCoord (form denominatorTerms)) = -9 :=
  eval_data _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The rational function used as quotient coordinate in the geometric certificate. -/
def parameter : CoverField :=
  aeval ratioCoord (form numeratorTerms) / aeval ratioCoord (form denominatorTerms)

theorem parameter_order : infinityPlace.ord parameter = -3 := by
  rw [parameter, infinityPlace.ord_div numerator_at_infty.1 denominator_at_infty.1,
    numerator_at_infty.2, denominator_at_infty.2]
  decide

theorem parameter_transcendental : Transcendental ℂ parameter := by
  intro h
  have hh := infinityPlace.ord_eq_zero_of_isAlgebraic h
  rw [parameter_order] at hh
  contradiction

theorem parameter_degree_le :
    Module.finrank (IntermediateField.adjoin ℂ {parameter}) CoverField ≤ 96 :=
  finrank_adjoin_homogeneous_ratio_le (form_homogeneous numeratorTerms)
    (form_homogeneous denominatorTerms) denominator_at_infty.1

end
end Paper60.Level63.QuotientPencil
