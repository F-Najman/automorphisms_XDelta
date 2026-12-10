import Paper60.Exceptional108Work.Quadrics
import Paper60.Exceptional108Work.HilbertBoundData
import Paper60.HomogeneousEvaluation
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
import Mathlib.Tactic

/-!
# Hilbert-function bound for the ideal of Harrison's 28 quadrics of `X₀(108)`

We use degrevlex for the variable order `x₁ > ... > x₇ > x₁₀ > x₈ > x₉` (so `x₈, x₉` are the
two smallest variables, acting as a Noether normalization).  Pivot polynomials (explicit integer
combinations of monomial multiples of the quadrics) give 33 leading monomials in the other eight
variables; exactly 18 monomials in those variables are divisible by none of them.  Hence the
degree-`n` part of the coordinate ring has dimension at most `18 (n+1)`.
-/

namespace Paper60.Exceptional108

open MvPolynomial
open scoped MonomialOrder
attribute [local instance] MvPolynomial.weightedGradedAlgebra
noncomputable section

/-- The 28 quadrics as lists of `(coefficient, i, j)` meaning `c * x_i * x_j` (0-indexed). -/
def quadTriples : Fin 28 → List (ℤ × Fin 10 × Fin 10) :=
  ![[(1,2,3),(1,5,8),(-1,4,9)],
  [(1,0,1),(-1,5,8),(-1,4,9)],
  [(1,1,5),(-1,2,6),(1,0,9)],
  [(1,3,4),(-1,0,7),(1,5,9)],
  [(1,0,7),(-1,2,8),(1,5,9)],
  [(1,3,5),(1,0,6),(-1,2,9)],
  [(1,3,6),(-2,7,8),(1,1,9)],
  [(1,2,6),(-2,4,7),(1,0,9)],
  [(1,1,4),(-2,2,7),(1,0,8)],
  [(1,1,4),(-2,5,6),(-1,0,8)],
  [(1,1,3),(1,6,8),(-2,7,9)],
  [(1,0,6),(-2,4,8),(1,2,9)],
  [(1,1,2),(-1,4,6),(-2,5,7)],
  [(1,1,2),(1,0,3),(-2,4,6)],
  [(1,6,6),(-1,1,7),(-1,3,8),(1,9,9)],
  [(1,0,0),(-1,2,2),(2,4,5)],
  [(3,0,4),(-2,3,7),(-1,1,8)],
  [(3,5,5),(-1,6,6),(1,9,9)],
  [(3,0,2),(-1,6,8),(-2,7,9)],
  [(3,0,5),(1,3,6),(-1,1,9)],
  [(3,2,5),(-1,1,6),(1,3,9)],
  [(3,2,4),(-1,6,6),(-1,1,7),(-1,9,9)],
  [(3,0,0),(-1,3,3),(-2,8,9)],
  [(1,1,1),(-3,2,2),(2,8,9)],
  [(1,1,1),(1,3,3),(-4,6,7),(2,8,9)],
  [(1,1,6),(-4,7,7),(2,8,8),(1,3,9)],
  [(1,3,7),(1,1,8),(-2,6,9)],
  [(3,4,4),(-1,1,6),(-1,8,8),(-1,3,9)]]

private abbrev Exponent := Fin 10 → ℕ
private abbrev Term := Exponent × ℤ
variable {K : Type*} [Field K]

private abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 10) K

private def finsupp (e : Exponent) : Fin 10 →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] private theorem finsupp_apply (e : Exponent) (i : Fin 10) : finsupp e i = e i := by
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

private def exponentKey (a : Exponent) : ℕ := ∑ i : Fin 10, a i * 5 ^ i.val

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

private theorem polynomial_normalize (ts : List Term) :
    polynomial (K := K) (normalize ts) = polynomial (K := K) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change polynomial (K := K) (insertTerm t (normalize ts)) = _
    rw [polynomial_insertTerm, ih, polynomial_cons]

private def coordinateExponent (i j : Fin 10) : Exponent :=
  fun k ↦ (if i = k then 1 else 0) + (if j = k then 1 else 0)

private def quadTerms (j : Fin 28) : List Term :=
  (quadTriples j).map fun t ↦ (coordinateExponent t.2.1 t.2.2, t.1)

/-- Harrison's quadrics as polynomials, in the original coordinates. -/
def quadricPoly (K : Type*) [Field K] (j : Fin 28) : MvPolynomial (Fin 10) K :=
  polynomial (K := K) (quadTerms j)

private theorem finsupp_coordinateExponent (i j : Fin 10) :
    finsupp (coordinateExponent i j) = Finsupp.single i 1 + Finsupp.single j 1 := by
  ext k
  simp [coordinateExponent, Finsupp.single_apply]

private theorem aeval_coordinateTerm {L : Type*} [CommRing L] [Algebra K L] (x : Fin 10 → L)
    (i j : Fin 10) (c : ℤ) :
    MvPolynomial.aeval x (termValue (K := K) (coordinateExponent i j, c)) = (c : L) * x i * x j := by
  rw [termValue, aeval_monomial, finsupp_coordinateExponent, Finsupp.prod_add_index]
  · simp [mul_assoc]
  · simp
  · intro a _ u v
    exact pow_add _ _ _

private theorem aeval_triples {L : Type*} [CommRing L] [Algebra K L] (x : Fin 10 → L)
    (ts : List (ℤ × Fin 10 × Fin 10)) :
    MvPolynomial.aeval x (polynomial (K := K)
      (ts.map fun t ↦ (coordinateExponent t.2.1 t.2.2, t.1))) =
      (ts.map fun t ↦ (t.1 : L) * x t.2.1 * x t.2.2).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, polynomial_cons, map_add, List.sum_cons, ih]
    rw [aeval_coordinateTerm]

theorem aeval_quadricPoly {K L : Type*} [Field K] [CommRing L] [Algebra K L] (x : Fin 10 → L)
    (j : Fin 28) : MvPolynomial.aeval x (quadricPoly K j) = q x j := by
  unfold quadricPoly quadTerms
  rw [aeval_triples]
  fin_cases j <;> simp [quadTriples, q] <;> ring

private def weightOne : Fin 10 → ℕ := fun _ ↦ 1

private theorem coordinateExponent_weight (i j : Fin 10) :
    Finsupp.weight (fun _ : Fin 10 ↦ (1 : ℕ)) (finsupp (coordinateExponent i j)) = 2 := by
  rw [Finsupp.weight_eq_sum]
  simp [coordinateExponent, Finset.sum_add_distrib, Finset.sum_ite_eq]

private theorem polynomial_mem_submodule (H : Submodule K (Poly K)) (ts : List Term)
    (h : ∀ t ∈ ts, termValue (K := K) t ∈ H) : polynomial (K := K) ts ∈ H := by
  induction ts with
  | nil => exact H.zero_mem
  | cons t ts ih =>
    rw [polynomial_cons]
    exact H.add_mem (h t (by simp)) (ih fun u hu ↦ h u (by simp [hu]))

theorem quadricPoly_isHomogeneous (K : Type*) [Field K] (j : Fin 28) :
    (quadricPoly K j).IsHomogeneous 2 := by
  let H := weightedHomogeneousSubmodule K (fun _ : Fin 10 ↦ (1 : ℕ)) 2
  change polynomial (K := K) (quadTerms j) ∈ H
  apply polynomial_mem_submodule
  intro t ht
  unfold quadTerms at ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact isWeightedHomogeneous_monomial _ _ _ (coordinateExponent_weight _ _)

/-- The ideal generated by the 28 quadrics. -/
def quadricIdeal (K : Type*) [Field K] : Ideal (MvPolynomial (Fin 10) K) :=
  Ideal.span (Set.range (quadricPoly K))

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

private def expandCombination (ws : List (Fin 28 × Exponent × ℤ)) : List Term :=
  ws.flatMap fun w ↦ shifted w.2.1 w.2.2 (quadTerms w.1)

private theorem polynomial_expandCombination_mem (ws : List (Fin 28 × Exponent × ℤ)) :
    polynomial (K := K) (expandCombination ws) ∈ quadricIdeal K := by
  induction ws with
  | nil => exact Ideal.zero_mem _
  | cons w ws ih =>
    change polynomial (K := K) (shifted w.2.1 w.2.2 (quadTerms w.1) ++ expandCombination ws) ∈ _
    rw [polynomial_append, polynomial_shifted]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w.1, rfl⟩)) ih

/-- Rank of each variable in the monomial order: `x₁ > ... > x₇ > x₁₀ > x₈ > x₉`
(variables are listed with the rank of the *largest* being the smallest number). -/
def rk : Fin 10 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 7]

theorem rk_injective : Function.Injective rk := by decide +kernel

/-- The linear order on `Fin 10` by rank. -/
def rkOrder : LinearOrder (Fin 10) := LinearOrder.lift' rk rk_injective

theorem rkWF : @WellFoundedGT (Fin 10)
    (@Preorder.toLT _ (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ rkOrder))) :=
  @Finite.to_wellFoundedGT (Fin 10) _
    (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ rkOrder))

/-- Degrevlex for the variable order `x₁ > ... > x₇ > x₁₀ > x₈ > x₉`. -/
def hOrder : MonomialOrder (Fin 10) :=
  @TauCeti.MonomialOrder.degRevLex (Fin 10) rkOrder rkWF

private def reverseLexLess (a b : Exponent) : Prop :=
  (∑ i, a i) < (∑ i, b i) ∨ (∑ i, a i) = (∑ i, b i) ∧
    ∃ i : Fin 10, (∀ j : Fin 10, rk i < rk j → a j = b j) ∧ b i < a i

private instance (a b : Exponent) : Decidable (reverseLexLess a b) := by
  unfold reverseLexLess
  infer_instance

private theorem reverseLexLess_lt {a b : Exponent} (h : reverseLexLess a b) :
    finsupp a ≺[hOrder] finsupp b := by
  unfold hOrder
  rw [@TauCeti.MonomialOrder.degRevLex_lt_iff (Fin 10) rkOrder rkWF,
    @TauCeti.DegRevLex.lt_iff_exists (Fin 10) rkOrder]
  simp only [TauCeti.ofDegRevLex_toDegRevLex, Finsupp.degree_eq_sum, finsupp_apply]
  exact h

/-- Leading exponent of the `q`-th pivot. -/
def hilbertLeading (q : Fin 33) : Fin 10 → ℕ := ((hilbertPivots q).headD (fun _ ↦ 0, 0)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pivot_check :
    ∀ q : Fin 33,
      let ts := hilbertPivots q
      normalize (expandCombination (hilbertCombos q)) = normalize ts ∧
        ts.head?.isSome = true ∧
        (∀ t ∈ ts.head?, t.2 ≠ 0 ∧ reverseLexLess 0 t.1) ∧
        (∀ t ∈ ts.tail, reverseLexLess t.1 (hilbertLeading q)) := by
  decide +kernel

private theorem tail_degree {ts : List Term} {d : Exponent} (hd : reverseLexLess 0 d)
    (ht : ∀ t ∈ ts, reverseLexLess t.1 d) :
    hOrder.degree (polynomial (K := K) ts) ≺[hOrder] finsupp d := by
  induction ts with
  | nil =>
    have hz : finsupp (0 : Exponent) = 0 := by ext i; simp
    simpa [hz] using reverseLexLess_lt hd
  | cons t ts ih =>
    rw [polynomial_cons]
    have h₁ := reverseLexLess_lt (ht t (by simp))
    have ht' := ih (fun u hu ↦ ht u (by simp [hu]))
    have h₂ : hOrder.degree (termValue (K := K) t) ≺[hOrder] finsupp d :=
      (hOrder.degree_monomial_le _).trans_lt h₁
    refine (hOrder.degree_add_le).trans_lt ?_
    rw [sup_lt_iff]
    exact ⟨h₂, ht'⟩

private theorem leading_of_pivot [CharZero K] (q : Fin 33) :
    ∃ p ∈ quadricIdeal K, p ≠ 0 ∧ ∀ j : Fin 10, hOrder.degree p j = hilbertLeading q j := by
  classical
  let ts := hilbertPivots q
  have hc := pivot_check q
  change normalize (expandCombination (hilbertCombos q)) = normalize ts ∧
    ts.head?.isSome = true ∧
    (∀ t ∈ ts.head?, t.2 ≠ 0 ∧ reverseLexLess 0 t.1) ∧
    (∀ t ∈ ts.tail, reverseLexLess t.1 (hilbertLeading q)) at hc
  obtain ⟨hn, hs, hh, ht⟩ := hc
  have hem : polynomial (K := K) ts = polynomial (K := K) (expandCombination (hilbertCombos q)) := by
    rw [← polynomial_normalize ts, ← polynomial_normalize (expandCombination _), hn]
  refine ⟨polynomial (K := K) ts, hem ▸ polynomial_expandCombination_mem _, ?_⟩
  cases hts : ts with
  | nil => simp [hts] at hs
  | cons t rest =>
    obtain ⟨hcoeff, hpos⟩ := hh t (by simp [hts])
    have hhead : t.1 = hilbertLeading q := by
      have h2 : hilbertPivots q = t :: rest := hts
      simp [hilbertLeading, h2]
    have hd := tail_degree (K := K) hpos (by simpa [hts, hhead] using ht)
    have hcoeff' : (t.2 : K) ≠ 0 := by exact_mod_cast hcoeff
    have hm : hOrder.degree (termValue (K := K) t) = finsupp t.1 := by
      unfold termValue
      rw [MonomialOrder.degree_monomial, ite_eq_right hcoeff']
    have hmain : hOrder.degree (polynomial (K := K) (t :: rest)) = finsupp t.1 := by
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

/-! ### Counting standard monomials -/

private def seedExponent (a : (Fin 7 → Bool) × Fin 3) (j : Fin 10) : ℕ :=
  if h : j.val < 7 then (a.1 ⟨j.val, h⟩).toNat
  else if j = 9 then a.2.val else 0

private def Seed :=
  {a : (Fin 7 → Bool) × Fin 3 //
    ∀ q : Fin 33, ¬ (∀ j : Fin 10, hilbertLeading q j ≤ seedExponent a j)}

private instance : Fintype Seed := Fintype.subtype
  (Finset.univ.filter fun a : (Fin 7 → Bool) × Fin 3 ↦
    ∀ q : Fin 33, ¬ (∀ j : Fin 10, hilbertLeading q j ≤ seedExponent a j))
  (by intro a; simp)

set_option maxRecDepth 8192 in
private theorem seed_card : Nat.card Seed = 18 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxRecDepth 8192 in
theorem finrank_hilbert_le
    (I : Ideal (MvPolynomial (Fin 10) K))
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule K (fun _ : Fin 10 ↦ (1 : ℕ))))
    (leading : ∀ q : Fin 33, ∃ p ∈ I, p ≠ 0 ∧
      ∀ j : Fin 10, hOrder.degree p j = hilbertLeading q j) (n : ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K (fun _ : Fin 10 ↦ (1 : ℕ)) n).map
      (Ideal.Quotient.mkₐ K I).toLinearMap) ≤ 18 * (n + 1) := by
  rw [hOrder.finrank_map_weightedHomogeneousSubmodule hI n]
  let S := ↥(hOrder.standardMonomials I ∩ {c | Finsupp.weight (fun _ : Fin 10 ↦ (1 : ℕ)) c = n})
  change Nat.card S ≤ _
  have avoid (a : S) (q : Fin 33) : ¬ ∀ j : Fin 10, hilbertLeading q j ≤ a.val j := by
    obtain ⟨p, hp, hnz, hj⟩ := leading q
    intro h
    apply a.property.1 p hp hnz
    exact fun j ↦ hj j ▸ h j
  have sq : ∀ j : Fin 7, ∃ q : Fin 33,
      ∀ i : Fin 10, hilbertLeading q i = if i.val = j.val then 2 else 0 := by
    decide +kernel
  have cube : ∀ i : Fin 10, hilbertLeading 32 i = if i.val = 9 then 3 else 0 := by
    decide +kernel
  have b7 (a : S) (j : Fin 7) : a.val ⟨j.val, by omega⟩ < 2 := by
    obtain ⟨q, hq⟩ := sq j
    by_contra hb
    apply avoid a q
    intro i
    rw [hq]
    split_ifs with h
    · have he : i = ⟨j.val, by omega⟩ := Fin.ext h
      rw [he]
      omega
    · exact Nat.zero_le _
  have b9 (a : S) : a.val 9 < 3 := by
    by_contra hb
    apply avoid a 32
    intro i
    rw [cube]
    split_ifs with h
    · have he : i = 9 := Fin.ext h
      rw [he]
      omega
    · exact Nat.zero_le _
  let seed : S → (Fin 7 → Bool) × Fin 3 :=
    fun a ↦ (fun j ↦ decide (a.val ⟨j.val, by omega⟩ = 1), ⟨a.val 9, b9 a⟩)
  have he (a : S) (j : Fin 10) (hj : j.val < 7 ∨ j = 9) :
      seedExponent (seed a) j = a.val j := by
    by_cases h : j.val < 7
    · have hh := b7 a (⟨j.val, h⟩ : Fin 7)
      dsimp [seedExponent, seed]
      rw [dite_eq_left h]
      by_cases h1 : a.val j = 1
      · simp [h1]
      · have : a.val j = 0 := by
          change a.val j < 2 at hh
          omega
        simp [this]
    · have hj9 : j = 9 := by
        rcases hj with hj | hj
        · omega
        · exact hj
      subst j
      simp [seedExponent, seed]
  have hz : ∀ q : Fin 33, hilbertLeading q 7 = 0 ∧ hilbertLeading q 8 = 0 := by
    decide +kernel
  let pack : S → Seed := fun a ↦ ⟨seed a, fun q h ↦ avoid a q fun j ↦ by
    by_cases hj : j.val < 7 ∨ j = 9
    · simpa only [he a j hj] using h j
    · have h7 : j = 7 ∨ j = 8 := by
        push_neg at hj
        omega
      rcases h7 with h7 | h7
      · rw [h7, (hz q).1]
        exact Nat.zero_le _
      · rw [h7, (hz q).2]
        exact Nat.zero_le _⟩
  have sumEq (a : S) : ∑ j : Fin 10, a.val j = n := by
    have := a.property.2
    simpa [Finsupp.weight_eq_sum] using this
  have freeBound (a : S) : a.val 7 < n + 1 := by
    have h : a.val 7 ≤ ∑ j : Fin 10, a.val j :=
      Finset.single_le_sum (f := fun j ↦ a.val j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    rw [sumEq a] at h
    omega
  let f : S → Seed × Fin (n + 1) := fun a ↦ (pack a, ⟨a.val 7, freeBound a⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have hs : seed a = seed b := congrArg (fun z : Seed × Fin (n+1) ↦ z.1.val) hab
    have h7 : a.val 7 = b.val 7 := congrArg (fun z : Seed × Fin (n+1) ↦ z.2.val) hab
    have first (j : Fin 10) (hj : j ≠ 8) : a.val j = b.val j := by
      by_cases hsmall : j.val < 7 ∨ j = 9
      · exact (he a j hsmall).symm.trans ((congrArg (fun s ↦ seedExponent s j) hs).trans
          (he b j hsmall))
      · have hje : j = 7 := by
          push_neg at hsmall
          have : j.val ≠ 8 := fun h ↦ hj (Fin.ext h)
          have : j.val ≠ 9 := fun h ↦ hsmall.2 (Fin.ext h)
          exact Fin.ext (by omega)
        simpa [hje] using h7
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 10)).erase 8, a.val j =
        ∑ j ∈ (Finset.univ : Finset (Fin 10)).erase 8, b.val j :=
      Finset.sum_congr rfl fun j hj ↦ first j (Finset.mem_erase.mp hj).1
    have ha := Finset.sum_erase_add (Finset.univ : Finset (Fin 10))
      (fun j ↦ a.val j) (Finset.mem_univ (8 : Fin 10))
    have hb := Finset.sum_erase_add (Finset.univ : Finset (Fin 10))
      (fun j ↦ b.val j) (Finset.mem_univ (8 : Fin 10))
    rw [sumEq a] at ha
    rw [sumEq b] at hb
    apply Subtype.ext
    ext j
    by_cases hj : j = 8
    · subst j
      omega
    · exact first j hj
  exact (Nat.card_le_card_of_injective f hf).trans_eq
    (by rw [Nat.card_prod, seed_card, Nat.card_fin])

/-- The Hilbert function of the ideal of Harrison's 28 quadrics is at most `18 (n+1)`
(the true Hilbert polynomial is `18 n - 9`). -/
theorem quadricIdeal_hilbertFunction_le (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    HomogeneousEvaluation.hilbertFunction (quadricIdeal K) n ≤ 18 * (n + 1) := by
  apply finrank_hilbert_le (quadricIdeal K)
  · apply Ideal.homogeneous_span
    rintro _ ⟨q, rfl⟩
    exact ⟨2, quadricPoly_isHomogeneous K q⟩
  · exact leading_of_pivot

end

end Paper60.Exceptional108

#print axioms Paper60.Exceptional108.quadricIdeal_hilbertFunction_le
#print axioms Paper60.Exceptional108.aeval_quadricPoly
#print axioms Paper60.Exceptional108.quadricPoly_isHomogeneous
