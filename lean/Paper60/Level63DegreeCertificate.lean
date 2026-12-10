import Paper60.Level63DegreeBound
import Paper60.Level63DegreeCertificateData
import Paper60.Level63CanonicalGeneratorsData
import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
import Mathlib.Tactic

/-! Initial monomials of combinations of the actual 21 released quadrics. -/

namespace Paper60.Level63

open MvPolynomial TauCeti
open scoped MonomialOrder

attribute [local instance] MvPolynomial.weightedGradedAlgebra
noncomputable section

private abbrev Exponent := Fin 9 → ℕ
private abbrev Term := Exponent × ℤ
variable {K : Type*} [Field K]

private abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 9) K

private def finsupp (e : Exponent) : Fin 9 →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] private theorem finsupp_apply (e : Exponent) (i : Fin 9) : finsupp e i = e i := by
  simp [finsupp]

private def eadd (a b : Exponent) : Exponent := fun i ↦ a i + b i

private theorem finsupp_eadd (a b : Exponent) : finsupp (eadd a b) = finsupp a + finsupp b := by
  ext i
  simp [eadd]

private def termValue (t : Term) : Poly K := monomial (finsupp t.1) (t.2 : K)

private def polynomial (ts : List Term) : Poly K := (ts.map (termValue (K := K))).sum

@[simp] private theorem polynomial_nil : polynomial (K := K) [] = 0 := rfl
@[simp] private theorem polynomial_cons (t : Term) (ts : List Term) :
    polynomial (K := K) (t :: ts) = termValue (K := K) t + polynomial (K := K) ts := rfl

private theorem polynomial_append (a b : List Term) :
    polynomial (K := K) (a ++ b) = polynomial (K := K) a + polynomial (K := K) b := by
  simp [polynomial, List.sum_append]

private def exponentKey (a : Exponent) : ℕ := ∑ i : Fin 9, a i * 5 ^ i.val

private def insertTerm (t : Term) : List Term → List Term
  | [] => if t.2 = 0 then [] else [t]
  | u :: us =>
    if t.2 = 0 then u :: us
    else if t.1 = u.1 then
      if t.2 + u.2 = 0 then us else (u.1, t.2 + u.2) :: us
    else if exponentKey t.1 < exponentKey u.1 then t :: u :: us
    else u :: insertTerm t us

private theorem termValue_add_coeff (e : Exponent) (x y : ℤ) :
    termValue (K := K) (e, x + y) = termValue (K := K) (e, x) + termValue (K := K) (e, y) := by
  ext m
  simp only [termValue, Int.cast_add, map_add]

private theorem polynomial_insertTerm (t : Term) (ts : List Term) :
    polynomial (K := K) (insertTerm t ts) = termValue (K := K) t + polynomial (K := K) ts := by
  induction ts with
  | nil =>
    simp only [insertTerm, polynomial_nil, add_zero]
    split <;> simp_all [termValue]
  | cons u us ih =>
    simp only [insertTerm]
    split
    · simp_all [termValue]
    next hn =>
      split
      next he =>
        rcases t with ⟨e, x⟩
        rcases u with ⟨f, y⟩
        change e = f at he
        subst f
        rw [polynomial_cons, ← add_assoc, ← termValue_add_coeff]
        split <;> simp_all [termValue]
      · split
        · rfl
        · simp only [polynomial_cons, ih]
          ac_rfl

private def normalize (ts : List Term) : List Term := ts.foldr insertTerm []

private theorem polynomial_normalize (ts : List Term) : polynomial (K := K) (normalize ts) = polynomial (K := K) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change polynomial (K := K) (insertTerm t (normalize ts)) = _
    rw [polynomial_insertTerm, ih, polynomial_cons]

/-- Variables in coordinate order (x_2,ldots,x_8,x_1,x_9). -/
def projectionCoordinates : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 0, 8]

private def coordinateExponent (i j : Fin 9) : Exponent :=
  fun k ↦ (if i = k then 1 else 0) + (if j = k then 1 else 0)

private def matrixTerms (q : Fin 21) : List Term :=
  ((List.finRange 9).flatMap fun i ↦ (List.finRange 9).map fun j ↦
    (coordinateExponent i j,
      CanonicalGenerators.quadrics q (projectionCoordinates i) (projectionCoordinates j))).filter
    (fun t ↦ t.2 != 0)

/-- The released matrix quadrics as polynomials in projection order. -/
def projectionQuadricOver (K : Type*) [Field K] (q : Fin 21) : Poly K := polynomial (K := K) (matrixTerms q)

/-- The released equations are defined by integers and commute with change of coefficients. -/
theorem map_projectionQuadricOver {L : Type*} [Field L] (f : K →+* L) (q : Fin 21) :
    MvPolynomial.map f (projectionQuadricOver K q) = projectionQuadricOver L q := by
  simp [projectionQuadricOver, polynomial, termValue, map_list_sum, List.map_map,
    Function.comp_def, map_monomial]
  rfl

private theorem polynomial_filter_ne_zero (ts : List Term) :
    polynomial (K := K) (ts.filter fun t ↦ t.2 != 0) = polynomial ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.2 = 0
    · have hzero : termValue (K := K) t = 0 := by simp [termValue, h]
      simp [h, hzero, ih]
    · simp [h, ih]

private theorem polynomial_flatMap {ι : Type*} (is : List ι) (ts : ι → List Term) :
    polynomial (K := K) (is.flatMap ts) = (is.map fun i ↦ polynomial (K := K) (ts i)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [List.flatMap_cons, polynomial_append, ih]

private theorem finsupp_coordinateExponent (i j : Fin 9) :
    finsupp (coordinateExponent i j) = Finsupp.single i 1 + Finsupp.single j 1 := by
  ext k
  simp [coordinateExponent, Finsupp.single_apply]

private theorem eval_coordinateTerm (x : Fin 9 → K) (i j : Fin 9) (c : ℤ) :
    MvPolynomial.eval x (termValue (coordinateExponent i j, c)) = (c : K) * x i * x j := by
  rw [termValue, eval_monomial, finsupp_coordinateExponent, Finsupp.prod_add_index]
  · simp [mul_assoc]
  · simp
  · intro a _ u v
    exact pow_add _ _ _

/-- The rational or complex polynomial evaluates to the quadratic form of the
released matrix after the specified coordinate permutation. -/
theorem eval_projectionQuadricOver (q : Fin 21) (x : Fin 9 → K) :
    MvPolynomial.eval x (projectionQuadricOver K q) =
      ∑ i : Fin 9, ∑ j : Fin 9,
        (CanonicalGenerators.quadrics q (projectionCoordinates i) (projectionCoordinates j) : K) *
          x i * x j := by
  rw [projectionQuadricOver, matrixTerms, polynomial_filter_ne_zero, polynomial_flatMap, map_list_sum]
  simp only [polynomial, List.map_map, Function.comp_apply,
    eval_coordinateTerm, ← Fin.sum_univ_def, map_sum]

/-- The ideal generated by the 21 released quadrics in projection order. -/
def projectionIdealOver (K : Type*) [Field K] : Ideal (Poly K) := Ideal.span (Set.range (projectionQuadricOver K))

private def shifted (e : Exponent) (c : ℤ) (ts : List Term) : List Term :=
  ts.map fun t ↦ (eadd e t.1, c * t.2)

private theorem polynomial_shifted (e : Exponent) (c : ℤ) (ts : List Term) :
    polynomial (K := K) (shifted e c ts) = termValue (K := K) (e, c) * polynomial (K := K) ts := by
  induction ts with
  | nil => simp [shifted]
  | cons t ts ih =>
    change polynomial (K := K) ((eadd e t.1, c * t.2) :: shifted e c ts) = _
    rw [polynomial_cons, polynomial_cons, ih, mul_add]
    simp [termValue, finsupp_eadd, monomial_mul_monomial]

private def expandCombination (ws : List (Fin 21 × Exponent × ℤ)) : List Term :=
  ws.flatMap fun w ↦ shifted w.2.1 w.2.2 (matrixTerms w.1)

private theorem polynomial_expandCombination_mem (ws : List (Fin 21 × Exponent × ℤ)) :
    polynomial (K := K) (expandCombination ws) ∈ projectionIdealOver K := by
  induction ws with
  | nil => exact Ideal.zero_mem _
  | cons w ws ih =>
    change polynomial (K := K) (shifted w.2.1 w.2.2 (matrixTerms w.1) ++ expandCombination ws) ∈ _
    rw [polynomial_append, polynomial_shifted]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w.1, rfl⟩)) ih

private def reverseLexLess (a b : Exponent) : Prop :=
  (∑ i, a i) < (∑ i, b i) ∨ (∑ i, a i) = (∑ i, b i) ∧
    ∃ i : Fin 9, (∀ j : Fin 9, i < j → a j = b j) ∧ b i < a i

private instance (a b : Exponent) : Decidable (reverseLexLess a b) := by
  unfold reverseLexLess
  infer_instance

private theorem reverseLexLess_lt {a b : Exponent} (h : reverseLexLess a b) :
    finsupp a ≺[TauCeti.MonomialOrder.degRevLex] finsupp b := by
  simpa [reverseLexLess, TauCeti.MonomialOrder.degRevLex_lt_iff,
    DegRevLex.lt_iff_exists, Finsupp.degree_eq_sum] using h

set_option maxRecDepth 8192 in
private theorem pivot_check :
    ∀ q : Fin 26,
      let ts := projectionPivots q
      normalize (expandCombination (projectionCombinations q)) = normalize ts ∧
        ts.head?.isSome = true ∧
        (∀ t ∈ ts.head?, t.1 = projectionLeading q ∧ t.2 ≠ 0 ∧ reverseLexLess 0 t.1) ∧
        (∀ t ∈ ts.tail, reverseLexLess t.1 (projectionLeading q)) := by
  decide +kernel

/-- The displayed reduced Gröbner relations all belong to the released ideal. -/
theorem projectionPivot_mem (q : Fin 26) :
    polynomial (K := K) (projectionPivots q) ∈ projectionIdealOver K := by
  have h := (pivot_check q).1
  rw [← polynomial_normalize (projectionPivots q), ← h, polynomial_normalize]
  exact polynomial_expandCombination_mem _

/-- Evaluation of one reduced Gröbner relation is the sum of its listed monomials. -/
theorem eval_projectionPivot (q : Fin 26) (x : Fin 9 → K) :
    MvPolynomial.eval x (polynomial (K := K) (projectionPivots q)) =
      ((projectionPivots q).map fun t ↦ (t.2 : K) * ∏ i : Fin 9, x i ^ t.1 i).sum := by
  unfold polynomial
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp [Function.comp_apply, termValue, eval_monomial, Finsupp.prod_fintype, finsupp_apply]

private theorem tail_degree {ts : List Term} {d : Exponent} (hd : reverseLexLess 0 d)
    (ht : ∀ t ∈ ts, reverseLexLess t.1 d) :
    TauCeti.MonomialOrder.degRevLex.degree (polynomial (K := K) ts) ≺[TauCeti.MonomialOrder.degRevLex]
      finsupp d := by
  let m := (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 9))
  induction ts with
  | nil =>
    have hz : finsupp (0 : Exponent) = 0 := by ext i; simp
    simpa [hz] using reverseLexLess_lt hd
  | cons t ts ih =>
    rw [polynomial_cons]
    have h₁ := reverseLexLess_lt (ht t (by simp))
    have ht' := ih (fun u hu ↦ ht u (by simp [hu]))
    have h₂ : m.degree (termValue (K := K) t) ≺[m] finsupp d :=
      (m.degree_monomial_le _).trans_lt h₁
    exact (m.degree_add_le).trans_lt (sup_lt_iff.mpr ⟨h₂, ht'⟩)

/-- Each of the 26 proposed leading monomials is realized by a nonzero polynomial
in the actual ideal, using only the certified integral combinations. -/
private theorem projection_leading_of_coefficient (q : Fin 26)
    (nonvanish : ∀ t ∈ (projectionPivots q).head?, (t.2 : K) ≠ 0) : ∃ p ∈ projectionIdealOver K, p ≠ 0 ∧
    ∀ j : Fin 9, TauCeti.MonomialOrder.degRevLex.degree p j = projectionLeading q j := by
  classical
  let ts := projectionPivots q
  have hc := pivot_check q
  change normalize (expandCombination (projectionCombinations q)) = normalize ts ∧
    ts.head?.isSome = true ∧
    (∀ t ∈ ts.head?, t.1 = projectionLeading q ∧ t.2 ≠ 0 ∧ reverseLexLess 0 t.1) ∧
    (∀ t ∈ ts.tail, reverseLexLess t.1 (projectionLeading q)) at hc
  obtain ⟨hn, hs, hh, ht⟩ := hc
  have hem : polynomial (K := K) ts = polynomial (K := K) (expandCombination (projectionCombinations q)) := by
    rw [← polynomial_normalize ts, ← polynomial_normalize (expandCombination _), hn]
  refine ⟨polynomial (K := K) ts, hem ▸ polynomial_expandCombination_mem _, ?_⟩
  cases hts : ts with
  | nil => simp [hts] at hs
  | cons t rest =>
    obtain ⟨hhead, hcoeff, hpos⟩ := hh t (by simp [hts])
    have hd := tail_degree (K := K) hpos (by simpa [hts, hhead] using ht)
    have hcoeff' : (t.2 : K) ≠ 0 := nonvanish t (by change t ∈ ts.head?; simp [hts])
    have hm : TauCeti.MonomialOrder.degRevLex.degree (termValue (K := K) t) = finsupp t.1 := by
      unfold termValue
      rw [MonomialOrder.degree_monomial, ite_eq_right hcoeff']
    have hmain : TauCeti.MonomialOrder.degRevLex.degree (polynomial (K := K) (t :: rest)) = finsupp t.1 := by
      rw [polynomial_cons, MonomialOrder.degree_add_of_lt, hm]
      rwa [hm]
    have hne : finsupp t.1 ≠ 0 := by
      intro hz
      have hh := reverseLexLess_lt hpos
      have hzero : finsupp (0 : Exponent) = 0 := by ext i; simp
      simp [hzero, hz] at hh
    refine ⟨?_, fun j ↦ by rw [hmain, finsupp_apply, hhead]⟩
    intro hz
    rw [hz, MonomialOrder.degree_zero] at hmain
    exact hne hmain.symm


theorem projection_leading_certified [CharZero K] (q : Fin 26) : ∃ p ∈ projectionIdealOver K, p ≠ 0 ∧
    ∀ j : Fin 9, TauCeti.MonomialOrder.degRevLex.degree p j = projectionLeading q j := by
  apply projection_leading_of_coefficient
  intro t ht
  exact_mod_cast ((pivot_check q).2.2.1 t ht).2.1

/-- The same integral witnesses survive reduction at 127 and every residue-field extension. -/
theorem projection_leading_at_127 [CharP K 127] (q : Fin 26) : ∃ p ∈ projectionIdealOver K, p ≠ 0 ∧
    ∀ j : Fin 9, TauCeti.MonomialOrder.degRevLex.degree p j = projectionLeading q j := by
  have check : ∀ r : Fin 26, ((projectionPivots r).head?.map
      (fun t ↦ decide (¬ (127 : ℤ) ∣ t.2))) = some true := by decide +kernel
  apply projection_leading_of_coefficient
  intro t ht he
  have hh := check q
  rw [Option.mem_def.mp ht] at hh
  have hnd : ¬ (127 : ℤ) ∣ t.2 := by simpa using hh
  exact hnd ((CharP.intCast_eq_zero_iff K 127 t.2).mp he)

private theorem coordinateExponent_weight (i j : Fin 9) :
    Finsupp.weight (fun _ : Fin 9 ↦ (1 : ℕ)) (finsupp (coordinateExponent i j)) = 2 := by
  rw [Finsupp.weight_eq_sum]
  simp [coordinateExponent, Finset.sum_add_distrib, Finset.sum_ite_eq]

private theorem polynomial_mem_submodule (H : Submodule K (Poly K)) (ts : List Term)
    (h : ∀ t ∈ ts, termValue (K := K) t ∈ H) : polynomial (K := K) ts ∈ H := by
  induction ts with
  | nil => exact H.zero_mem
  | cons t ts ih =>
    rw [polynomial_cons]
    exact H.add_mem (h t (by simp)) (ih fun u hu ↦ h u (by simp [hu]))

/-- Every equation in the explicit matrix presentation is homogeneous of degree two. -/
theorem projectionQuadric_homogeneous (K : Type*) [Field K] (q : Fin 21) :
    (projectionQuadricOver K q).IsWeightedHomogeneous (fun _ : Fin 9 ↦ (1 : ℕ)) 2 := by
  let H := weightedHomogeneousSubmodule K (fun _ : Fin 9 ↦ (1 : ℕ)) 2
  change polynomial (K := K) (matrixTerms q) ∈ H
  apply polynomial_mem_submodule
  intro t ht
  unfold matrixTerms at ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (List.mem_filter.mp ht).1
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact isWeightedHomogeneous_monomial _ _ _ (coordinateExponent_weight i j)

/-- In every degree the homogeneous coordinate quotient of the 21 released quadrics
has dimension at most `16 * (n + 1)`. -/
theorem projectionIdealOver_hilbertFunction_le (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K (fun _ : Fin 9 ↦ (1 : ℕ)) n).map
      (Ideal.Quotient.mkₐ K (projectionIdealOver K)).toLinearMap) ≤ 16 * (n + 1) := by
  apply finrank_projection_le TauCeti.MonomialOrder.degRevLex (projectionIdealOver K)
  · apply Ideal.homogeneous_span
    rintro _ ⟨q, rfl⟩
    exact ⟨2, projectionQuadric_homogeneous K q⟩
  · exact projection_leading_certified

/-- The homogeneous Hilbert-function bound for the released equations over any field
of characteristic 127. -/
theorem projectionIdealOver_hilbertFunction_le_at_127 (K : Type*) [Field K] [CharP K 127] (n : ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K (fun _ : Fin 9 ↦ (1 : ℕ)) n).map
      (Ideal.Quotient.mkₐ K (projectionIdealOver K)).toLinearMap) ≤ 16 * (n + 1) := by
  apply finrank_projection_le TauCeti.MonomialOrder.degRevLex (projectionIdealOver K)
  · apply Ideal.homogeneous_span
    rintro _ ⟨q, rfl⟩
    exact ⟨2, projectionQuadric_homogeneous K q⟩
  · exact projection_leading_at_127

/-- The rational polynomial associated to a released quadric. -/
abbrev projectionQuadric := projectionQuadricOver ℚ

/-- The rational ideal generated by the 21 released quadrics. -/
abbrev projectionIdeal := projectionIdealOver ℚ

/-- The rational Hilbert-function bound. -/
theorem projectionIdeal_hilbertFunction_le (n : ℕ) :
    Module.finrank ℚ ((weightedHomogeneousSubmodule ℚ (fun _ : Fin 9 ↦ (1 : ℕ)) n).map
      (Ideal.Quotient.mkₐ ℚ projectionIdeal).toLinearMap) ≤ 16 * (n + 1) :=
  projectionIdealOver_hilbertFunction_le ℚ n

end
end Paper60.Level63
