import Paper60.Level63WordRelations

/-! Sparse reduction by the 26 certified pivot relations. The verifier only
uses identities in the released quadratic ideal and never needs confluence. -/

namespace Paper60.Level63.SexticReduction

open MvPolynomial
open scoped BigOperators

abbrev Exponent := Fin 9 → ℕ
abbrev Sparse := List (Exponent × ℚ)

def mono {K : Type*} [CommMonoid K] (x : Fin 9 → K) (e : Exponent) : K :=
  ∏ i, x i ^ e i

theorem mono_add {K : Type*} [CommMonoid K] (x : Fin 9 → K) (e f : Exponent) :
    mono x (e + f) = mono x e * mono x f := by
  simp [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem projectedPivot_zero {K : Type*} [Field K] [Algebra ℂ K]
    (x : Fin 9 → K) (hx : onConeOver x) (q : Fin 26) :
    ((projectionPivots q).map fun t ↦ (t.2 : K) * mono (x ∘ projectionCoordinates) t.1).sum = 0 := by
  classical
  let xx := x ∘ projectionCoordinates
  have hker : projectionIdealOver K ≤ RingHom.ker (eval xx) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply RingHom.mem_ker.mpr
    have h := aeval_projectionQuadricOver_eq_quadricValueOver j x
    rw [aeval_def, eval₂_eq_eval_map, map_projectionQuadricOver] at h
    exact h.trans (hx j)
  simpa only [eval_projectionPivot, mono, xx] using
    RingHom.mem_ker.mp (hker (projectionPivot_mem q))

/-- Choose one pivot whose leading monomial divides the given monomial. -/
def applicable (e : Exponent) (q : Fin 26) : Bool :=
  match (projectionPivots q).head? with
  | none => false
  | some (a,c) => decide (c ≠ 0 ∧ ∀ i, a i ≤ e i)

def choosePivot (e : Exponent) : Option (Fin 26) :=
  (List.finRange 26).find? (applicable e)

private def expandPivot (e a : Exponent) (c : ℤ)
    (tail : List (Exponent × ℤ)) : Sparse :=
  tail.map fun (b,d) ↦ (e - a + b, -(d : ℚ) / (c : ℚ))

/-- One replacement, or the unchanged monomial if no leading term divides it. -/
def rewrite (e : Exponent) : Sparse :=
  match choosePivot e with
  | none => [(e, 1)]
  | some q =>
    match projectionPivots q with
    | [] => [(e, 1)]
    | (a,c) :: tail => expandPivot e a c tail

/-- Interpret a sparse rational combination in any field over the complex numbers. -/
def sparseValue {K : Type*} [Field K] [CharZero K] (x : Fin 9 → K) (t : Sparse) : K :=
  (t.map fun (e,c) ↦ (c : K) * mono x e).sum

private theorem sparseValue_pivot {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (x : Fin 9 → K) (hx : onConeOver x) (e a : Exponent) (c : ℤ)
    (tail : List (Exponent × ℤ)) (q : Fin 26)
    (hq : projectionPivots q = (a,c) :: tail) (hc : c ≠ 0) (ha : ∀ i, a i ≤ e i) :
    sparseValue (x ∘ projectionCoordinates) (expandPivot e a c tail) =
      mono (x ∘ projectionCoordinates) e := by
  let y := x ∘ projectionCoordinates
  have hp := projectedPivot_zero x hx q
  rw [hq, List.map_cons, List.sum_cons] at hp
  have hsum : (tail.map fun u ↦ ((u.2 : K) * mono y u.1)).sum = -(c : K) * mono y a := by
    change (c : K) * mono y a + (tail.map fun u ↦ ((u.2 : K) * mono y u.1)).sum = 0 at hp
    linear_combination hp
  have he : (e - a) + a = e := by
    funext i
    exact Nat.sub_add_cancel (ha i)
  have hcast : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
  unfold sparseValue expandPivot
  rw [List.map_map]
  have hmap :
      List.map ((fun u : Exponent × ℚ ↦ (u.2 : K) * mono y u.1) ∘
        (fun u : Exponent × ℤ ↦ (e - a + u.1, -(u.2 : ℚ) / (c : ℚ)))) tail =
      (tail.map fun u ↦ ((u.2 : K) * mono y u.1)).map
        (fun v ↦ (-(c : K)⁻¹ * mono y (e - a)) * v) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    simp [Function.comp_apply, Rat.cast_div, mono_add]
    ring
  change (List.map _ tail).sum = mono y e
  have hfac (s : K) (l : List K) : (l.map fun v ↦ s * v).sum = s * l.sum := by
    induction l with
    | nil => simp
    | cons h t ih => simp [ih, mul_add]
  rw [hmap, hfac, hsum]
  conv_rhs => rw [← he, mono_add]
  field_simp

theorem sparseValue_rewrite {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (x : Fin 9 → K) (hx : onConeOver x) (e : Exponent) :
    sparseValue (x ∘ projectionCoordinates) (rewrite e) = mono (x ∘ projectionCoordinates) e := by
  unfold rewrite
  split
  · simp [sparseValue]
  · rename_i q hq
    have h := List.find?_some hq
    split
    · simp [sparseValue]
    · rename_i a c tail htail
      have h' : c ≠ 0 ∧ ∀ i, a i ≤ e i := by
        simpa [applicable, htail] using h
      exact sparseValue_pivot x hx e a c tail q htail h'.1 h'.2

private def exponentKey (e : Exponent) : ℕ := ∑ i : Fin 9, e i * 7 ^ i.val

private def insertTerm (t : Exponent × ℚ) : Sparse → Sparse
  | [] => if t.2 = 0 then [] else [t]
  | u :: us =>
    if t.2 = 0 then u :: us
    else if t.1 = u.1 then
      if t.2 + u.2 = 0 then us else (u.1, t.2 + u.2) :: us
    else if exponentKey t.1 < exponentKey u.1 then t :: u :: us
    else u :: insertTerm t us

def normalize (p : Sparse) : Sparse := p.foldr insertTerm []
def scale (c : ℚ) (p : Sparse) : Sparse := p.map fun (e,d) ↦ (e, c*d)

private theorem value_insertTerm {K : Type*} [Field K] [CharZero K] (x : Fin 9 → K)
    (t : Exponent × ℚ) (p : Sparse) :
    sparseValue x (insertTerm t p) = (t.2 : K) * mono x t.1 + sparseValue x p := by
  induction p with
  | nil => simp only [insertTerm]; split <;> simp_all [sparseValue]
  | cons u us ih =>
    simp only [insertTerm]
    split
    · simp_all [sparseValue]
    next hn =>
      split
      next he =>
        have he' : mono x t.1 = mono x u.1 := congrArg (mono x) he
        split
        next hz =>
          have hz' : (t.2 : K) + (u.2 : K) = 0 := by exact_mod_cast hz
          change sparseValue x us = (t.2 : K) * mono x t.1 +
            ((u.2 : K) * mono x u.1 + sparseValue x us)
          rw [he']
          linear_combination -(mono x u.1) * hz'
        · simp [sparseValue, he', add_mul, add_assoc]
      · split
        · rfl
        · change (u.2 : K) * mono x u.1 + sparseValue x (insertTerm t us) =
            (t.2 : K) * mono x t.1 + ((u.2 : K) * mono x u.1 + sparseValue x us)
          rw [ih]
          ac_rfl

theorem value_normalize {K : Type*} [Field K] [CharZero K] (x : Fin 9 → K) (p : Sparse) :
    sparseValue x (normalize p) = sparseValue x p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change sparseValue x (insertTerm t (normalize ts)) = _
    rw [value_insertTerm, ih]
    rfl

private theorem value_scale {K : Type*} [Field K] [CharZero K] (x : Fin 9 → K)
    (c : ℚ) (p : Sparse) : sparseValue x (scale c p) = (c : K) * sparseValue x p := by
  unfold sparseValue scale
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro u _
  simp [Function.comp_apply, mul_assoc]

private theorem value_flatMap {K : Type*} [Field K] [CharZero K] {ι : Type*}
    (x : Fin 9 → K) (s : List ι) (f : ι → Sparse) :
    sparseValue x (s.flatMap f) = (s.map fun i ↦ sparseValue x (f i)).sum := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp [sparseValue]

private def rewriteSparse (p : Sparse) : Sparse :=
  normalize (p.flatMap fun (e,c) ↦ scale c (rewrite e))

private theorem value_rewriteSparse {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (x : Fin 9 → K) (hx : onConeOver x) (p : Sparse) :
    sparseValue (x ∘ projectionCoordinates) (rewriteSparse p) =
      sparseValue (x ∘ projectionCoordinates) p := by
  rw [rewriteSparse, value_normalize, value_flatMap]
  unfold sparseValue at ⊢
  congr 1
  apply List.map_congr_left
  intro u _
  change sparseValue (x ∘ projectionCoordinates) (scale u.2 (rewrite u.1)) = _
  rw [value_scale, sparseValue_rewrite x hx]

private def reduce (p : Sparse) : ℕ → Sparse
  | 0 => p
  | n + 1 =>
    let q := rewriteSparse p
    if q = p then p else reduce q n

/-- Reduce a monomial, collecting repeated exponents after every pass. The iteration
budget permits exact partial reductions as well as complete normal forms. -/
def reduceMonomial (n : ℕ) (e : Exponent) : Sparse :=
  reduce [(e,1)] n

/-- Every reduction budget preserves the evaluation in the cone. -/
theorem value_reduceMonomial {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
    (x : Fin 9 → K) (hx : onConeOver x) (n : ℕ) (e : Exponent) :
    sparseValue (x ∘ projectionCoordinates) (reduceMonomial n e) =
      mono (x ∘ projectionCoordinates) e := by
  let y := x ∘ projectionCoordinates
  have h (p : Sparse) : sparseValue y (reduce p n) = sparseValue y p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      unfold reduce
      dsimp only
      split
      · rfl
      · rw [ih, value_rewriteSparse x hx]
  rw [reduceMonomial, h]
  simp [sparseValue, y]

end Paper60.Level63.SexticReduction
